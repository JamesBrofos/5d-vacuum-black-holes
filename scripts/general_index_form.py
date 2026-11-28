"""Common positive form on all native axis rows of arbitrary signed rod lists."""

import numpy as np
import sympy as sp

from five_rod_system import C, IDENTITY, Rod, RodSystem, product


def mixed(system, i, j, y, pole=None):
    """Spatial self/cross pairing, or its residue in doubled y."""
    return mixed_rows(system,(i,system.rods[i].inverse[2]),(j,system.rods[j].inverse[2]),y,pole)


def mixed_rows(system, rod_row_i, rod_row_j, y, pole=None):
    i,ri=rod_row_i; j,rj=rod_row_j
    if i>j:
        return mixed_rows(system,rod_row_j,rod_row_i,y,pole)
    if pole is not None and i<=pole<j:
        return sp.S.Zero
    left=product([system.transition(t,y,True,t==pole) for t in reversed(range(i))])
    right=product([system.transition(t,y,False,t==pole) for t in range(j,len(system.z))])
    return -(ri@left@C@right.T@rj)


def alternating_system(left_count, right_count, lengths):
    """Static diagonal vacuum Weyl data with arbitrary positive axis lengths."""
    system=object.__new__(RodSystem)
    system.h=sp.S.One
    system.lengths=(*lengths[:left_count],system.h,*lengths[left_count:])
    system.z=np.array([sp.S.Zero,*np.cumsum(system.lengths)])
    unit=IDENTITY.copy()
    switch=np.array([[1,0,0],[0,0,1],[0,1,0]])
    horizon=np.array([[0,0,1],[1,0,0],[0,1,0]])
    before=[unit if i%2==0 else switch for i in range(left_count+1)]
    after=[switch if (right_count-i)%2==0 else unit for i in range(right_count+1)]
    bases=before+[horizon]+after
    zero=(sp.S.Zero,sp.S.Zero)
    system.rods=[Rod(mat,mat.T,zero,zero) for mat in bases]
    return system,left_count+1


def common_form(system, H, verify_infinity=False):
    axes=[i for i in range(len(system.rods)) if i!=H]
    N=len(axes)
    wind=sp.Matrix([list(system.rods[i].inverse[2,1:]) for i in axes]);m,n=wind.col(0),wind.col(1)
    assert not any(system.symmetry()) and not any(system.lower_gauges())
    left,right=m*m.T,n*n.T
    for pole,y in enumerate(system.z):
        G=sp.Matrix(N,N,lambda a,b:mixed(system,axes[a],axes[b],y,pole))
        for subset,sign in (([i for i,a in enumerate(axes) if a<=pole],1 if pole==H else -1),
                            ([i for i,a in enumerate(axes) if a>pole],-1 if pole+1==H else 1)):
            block=sp.zeros(N)
            for i in subset:
                for j in subset:
                    block[i,j]=G[i,j]
            assert block.rank()<=1 and all(sign*block[i,i]>=0 for i in subset)
            if sign==1:
                right+=block
            else:
                left-=block
        assert all(G[i,j]==0 for i,a in enumerate(axes) for j,b in enumerate(axes) if a<=pole<b)
    assert left==right
    Q=left
    assert all(Q[:i,:i].det()>0 for i in range(1,N+1))
    if verify_infinity:
        y=sp.Symbol('y')
        for a,i in enumerate(axes):
            for b,j in enumerate(axes):
                if a>b:
                    continue
                f=sp.cancel(mixed(system,i,j,y)); leading=sp.limit(y*f,y,sp.oo)
                assert leading==m[a]*m[b]-n[a]*n[b]
    angular=wind.T*Q.inv()*wind
    assert angular.det()>0 and angular[0,0]<=1 and angular[1,1]<=1
    hpair=[axes.index(H-1),axes.index(H+1)]
    block=Q.extract(hpair,hpair); lattice=wind.extract(hpair,[0,1])
    assert (block-lattice*angular.inv()*lattice.T).is_positive_semidefinite
    assert lattice.det()**2<=block.det()*angular.det()
    return lattice.det(),block.det(),angular.det()


def examples():
    q=sp.Rational
    for l,r,lengths in ((1,2,(q(2,7),q(4,3),q(5,8))),(2,1,(q(2,5),q(5,7),q(1,8))),
                        (2,2,(q(1,10),q(2,9),q(3,8),q(4,7))),(1,3,(q(7),q(1,10),q(4,7),q(3,5)))):
        model,H=alternating_system(l,r,lengths)
        print((l,r),common_form(model,H,True))
    slopes=(2,1,0); lengths=(q(1,9),q(10,189),q(95,189)); jumps=(-q(1,18),-q(5,189),q(10,189))
    model=RodSystem(slopes,lengths,[(q(0),f) for f in jumps],(q(0),q(0)),(q(0),q(0)))
    print('signed non-diagonal six-rod',common_form(model,1,True),extended_frames(model,1))



def extended_frames(system,H):
    axes=[i for i in range(len(system.rods)) if i!=H]
    N=len(axes); R=axes[-1]; tim=IDENTITY[0]
    rows=[(0,tim)]+[(i,system.rods[i].inverse[2]) for i in axes]+[(R,tim)]
    m=sp.Matrix([0]+[system.rods[i].inverse[2,1] for i in axes]+[0])
    n=sp.Matrix([0]+[system.rods[i].inverse[2,2] for i in axes]+[0])
    etl=sp.eye(N+2).col(0);etr=sp.eye(N+2).col(-1)
    Q=m*m.T+etl*etl.T;lower_form=n*n.T+etr*etr.T
    upper={};lower={};extra={};exweight={}
    for pole,y in enumerate(system.z):
        G=sp.Matrix(N+2,N+2,lambda a,b:mixed_rows(system,rows[a],rows[b],y,pole))
        assert G==G.T
        assert all(G[i,j]==0 for i,(a,_) in enumerate(rows) for j,(b,_) in enumerate(rows) if a<=pole<b)
        for is_upper in (True,False):
            subset=[i for i,(a,_) in enumerate(rows) if (a<=pole)==is_upper]
            which=pole if is_upper else pole+1
            sign=(1 if which==H else -1)*(1 if is_upper else -1)
            block=sp.zeros(N+2)
            for i in subset:
                for j in subset:
                    block[i,j]=sign*G[i,j]
            if which!=H:
                index=axes.index(which)+1
                val=block[index,index]
                col=block.col(index)/val
                (upper if is_upper else lower)[which] = (val,col)
            else:
                index=0 if is_upper else N+1
                val=(1 if is_upper else -1)*system.adapted(H,y,pole)[2,2]
                assert val>0 and val*block[index,index]==1
                extra[is_upper]=block;exweight[is_upper]=val
                col=block.col(index)/block[index,index];val=block[index,index]
            assert val>0 and block==val*col*col.T
            if sign<0:
                Q+=block
            else:
                lower_form+=block
    assert Q==lower_form and all(Q[:i,:i].det()>0 for i in range(1,N+3))
    if H==3 and N==6 and system.rods[H-1].inverse[2,1]==0:
        # The (2,2) seven-rod example falsifies independent removal of the
        # upper columns on the far left and the lower columns on the far right.
        G=Q[1:-1,1:-1]
        topl=[upper[i] for i in axes if i<H-1]
        botr=[lower[i] for i in axes if i>H+1]
        cols=lambda group:sp.Matrix.hstack(*(c[1:-1,0] for _,c in group))
        assert (cols(topl).T*G.inv()*cols(botr)).rank()==2
        remain=G-sum((q*c[1:-1,0]*c[1:-1,0].T for q,c in topl+botr),sp.zeros(N))
        assert remain.is_positive_semidefinite is False
    leftside=list(range(H+1));rightside=list(range(H+1,N+2))
    leftblock=Q.extract(leftside,leftside);rightblock=Q.extract(rightside,rightside)
    upperleft=sp.prod(v for i,(v,_) in upper.items() if i<H)
    lowerleft=sp.prod(v for i,(v,_) in lower.items() if i<H)
    upperright=sp.prod(v for i,(v,_) in upper.items() if H<i)
    lowerright=sp.prod(v for i,(v,_) in lower.items() if H<i)
    assert leftblock.det()==lowerleft/exweight[True] and upperleft<=leftblock.det()
    assert rightblock.det()==upperright/exweight[False] and lowerright<=rightblock.det()
    ul=sp.prod(v for v,_ in upper.values());ll=sp.prod(v for v,_ in lower.values())
    assert Q.det()==ul/exweight[False]==ll/exweight[True]
    post=[i for i in axes if H+1<i];pre=[i for i in axes if i<H-1]
    mixed_weights=sp.prod(upper[i][0] for i in pre)*sp.prod(lower[i][0] for i in post)
    W=sp.Matrix.hstack(etl,*(upper[i][1] for i in pre),m,n,*(lower[i][1] for i in post),etr)
    index=sp.Matrix([list(system.rods[i].inverse[2,1:]) for i in (H-1,H+1)]).det()
    assert W.det()**2==index**2
    bound=Q.det()/mixed_weights
    assert index**2<=bound
    return index,bound


if __name__=='__main__':
    examples()
    q=sp.Rational
    for l,r,lengths in ((1,2,(q(2,7),q(4,3),q(5,8))),(2,1,(q(2,5),q(5,7),q(1,8))),
                       (2,2,(q(1,10),q(2,9),q(3,8),q(4,7))),(1,3,(q(7),q(1,10),q(4,7),q(3,5)))):
        print('extended',l,r,extended_frames(*alternating_system(l,r,lengths)))
    for t in (q(0),q(1,2),q(9,10),q(99,100)):
        mp=RodSystem((),(),(),(t,q(0)),(t,q(0)))
        assert extended_frames(mp,1)==(-1,1/(1-t*t))
    ring_case=RodSystem((0,),(q(9,7),),((q(0),q(0)),),(q(8,7),q(0)),(q(1,2),q(0)))
    print('balanced ring',extended_frames(ring_case,1))
    from five_rod_split import SplitSystem
    from five_rod_system import five
    for p in ((1,-1,'5/7','5/7',0,0,0,0,0,'-1/7',0,'1/7'),
              (0,0,'9/25',1,1,0,'4/5',0,'1/5',0,0,0)):
        print('split',extended_frames(SplitSystem(*map(q,p)),2))
    a=five(1,*map(q,('1258623/2896577','1252125/2896577','2285360/2896577',0,
                       '125/224','891/8480','8037/59360','-7600509/23172616',
                       '-45/1484','298125/2896577')))
    print('same-side rotating',extended_frames(a,1))
    one,two=q(1,3),q(-1,2)
    j1=one*(1-two**2)/(1-one**2*two**2)
    j2=two*(1-one**2)/(1-one**2*two**2)
    print('two-spin Myers–Perry',extended_frames(RodSystem((),(),(),(j1,j2),(one,two)),1))
