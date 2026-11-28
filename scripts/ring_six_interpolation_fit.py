"""Search the balanced six-rod necessary moment equations in the returning chart.

These seven coordinates specify a projection of native data. Fits are never
classified as signed solutions without reconstruction and the full rod checks.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares
from scipy.stats import qmc


def scaled(value, *terms):
    return value/(sum(abs(x) for x in terms)+1.e-17)


def evaluate(params, spin_sign, extra=True):
    h,d,b,e,gamma = np.exp(params[:5])
    z = params[5]
    t = np.sinh(params[6])
    lengths = np.array([d, d+b, d+b+e])
    coords = h+lengths
    X,Y,Z = coords
    s,S = lengths[1:]
    D = coords*(1+lengths)+gamma
    inv = np.sqrt(coords*lengths/D)
    i0,i1,i2 = inv
    A = (e-b*(1-z)*t)/(b+e)
    B = 1+z*t-A
    c = inv*np.array([B*B,z*z,1])
    u = inv*np.array([1,t*t,A*A])
    m = np.array([B,-z*t,A])
    T=1-sum(c)
    w=1-sum(u)
    a=sum(u/coords)-w
    v=sum(u/lengths)-w
    co=sum(c/coords)
    cs=sum(c/lengths)
    p = T*(1-h-gamma)-gamma*co
    p1 = T*(1-gamma)-(h+gamma)*cs
    eq = [scaled(a*v-T*T,a*v,T*T),scaled(a*p-(h+gamma)*w*T,a*p,(h+gamma)*w*T),
          scaled(v*p1-gamma*w*T,v*p1,gamma*w*T)]
    mw=np.dot(coords,m-u)
    owj=w*(1-h-gamma)+mw
    eps=1-owj
    J=spin_sign*np.sqrt(max(0.,T*w)*gamma*(h+gamma))
    delta=i2*A
    aw=1-delta
    f_w=-i1*t-delta*z
    Delta=gamma+Z*owj-aw*D[-1]
    # Local affine-time recurrence on the terminal rod, cleared of omega1.
    eq += [scaled(D[1]*f_w-e*(J-z*(aw*(Y+1+S)-owj)),
                  D[1]*f_w,e*J,e*z*(aw*(Y+1+S)-owj))]
    # The first and second upper-pole complementary-row readings.
    eq += [scaled(X*d/i0-(X*(d+eps)+Delta)*B-J*(b+e)*t,
                  X*d/i0,(X*(d+eps)+Delta)*B,J*(b+e)*t),
           scaled(-Y*s*t/i1-(Y*(s+eps)+Delta)*z-J*e,
                  Y*s*t/i1,(Y*(s+eps)+Delta)*z,J*e)]
    if extra:
        # First and second right exterior time moments.  w times every
        # ordinary time residue is u_i-2m_i+P_i*c_i^2, a nonnegative square.
        weighted = np.array([(np.sqrt(i0)-B/np.sqrt(i0))**2,
                             (np.sqrt(i1)*t+z/np.sqrt(i1))**2,
                             (np.sqrt(i2)*A-1/np.sqrt(i2))**2])
        hmass=w*T*gamma
        er=1-h-gamma
        rhs1=v*np.dot(coords,weighted)+hmass
        eq.append(scaled(w*er*v-rhs1,w*er*v,rhs1))
        rhs2=v*(w*er**2+np.dot(coords**2,weighted)-w*gamma*(h+gamma)*(1-T))+h*hmass
        eq.append(scaled(v*owj**2-rhs2,v*owj**2,rhs2))
    # Only sign and strictness conditions whose failure invalidates the reconstruction.
    margins = [T,w,a,v,1-h-gamma,0.25-np.sqrt(h)-gamma]
    q,r=1/i2,1/i1
    Vw=w-aw**2
    # Multiply the retained time and determinant inequalities by w.
    Fw=w-q*Vw
    margins.extend([1-(1+Y/Z*r)/q,1-(1-z*z)/((q-1)/r),
                    scaled(Fw,w,q*Vw),scaled(Vw-w*Z*(1-i2*i2)-Y/e*r*f_w**2,
                                              Vw,w*Z,Y/e*r*f_w**2),
                    scaled((q-1)*(Vw+r*f_w**2)-r*Vw,
                           (q-1)*(Vw+r*f_w**2),r*Vw),
                    scaled(Fw*(z*z-1+(q-1)/r)-((q-1)*f_w+aw*z)**2,
                           Fw*(z*z-1+(q-1)/r),((q-1)*f_w+aw*z)**2)])
    return np.array(eq),np.array(margins),dict(h=h,d=d,b=b,e=e,gamma=gamma,z=z,t=t,
        T=T,omega1_sq=w,lower_value=a,upper_value=v,alpha_omega1=aw,j1_omega1=owj,J=J)


def search(count, seed, floor, iterations):
    # Allow each length to approach zero independently. The opening window
    # for h in this run is [floor,0.0085], fixed and reported.
    lo=np.r_[np.log([floor,1e-11,1e-11,1e-8,1e-12]),0.500000001,-9.]
    hi=np.r_[np.log([0.0085,.21,.21,100.,.249]),0.999999999,9.]
    samples=qmc.LatinHypercube(7,seed=seed).random(count)
    best=[]
    for i,line in enumerate(samples):
        initial=lo+(hi-lo)*line
        sign=(-1,1)[i%2]
        def fun(x):
            equ, margins,_=evaluate(x,sign)
            return np.r_[equ,np.minimum(0.,margins)]
        res=least_squares(fun,initial,bounds=(lo,hi),max_nfev=iterations,
                          xtol=3e-12,ftol=3e-13,gtol=3e-13)
        eq,mar,params=evaluate(res.x,sign)
        row=dict(seed=i,sign=sign,score=float(max(abs(fun(res.x)))),nfev=res.nfev,
                 eq=eq.tolist(),margins=mar.tolist(),params=params)
        best.append(row)
    return sorted(best,key=lambda row:row['score'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--count',type=int,default=18)
    parser.add_argument('--seed',type=int,default=28112026)
    parser.add_argument('--floor',type=float,default=1e-4)
    parser.add_argument('--iterations',type=int,default=110)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    rows=search(args.count,args.seed,args.floor,args.iterations)
    if args.output:
        args.output.write_text(json.dumps(dict(settings={k:v for k,v in vars(args).items() if k!='output'},models=rows),
                                          allow_nan=False,indent=2)+'\n')
    print(json.dumps(rows[:2],indent=2))
