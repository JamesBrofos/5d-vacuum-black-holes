"""Project the native horizon angular residue perpendicular to the two physical spins."""
import json
from decimal import Decimal
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_exterior_duality import check_sympy, check_arb
from ring_family import balanced_ring, two_spin_control
from ring_gauge_interval import certify


def control(kind,key):
    path=Path(__file__).resolve().parents[1]/'data'/f'ring-split-winding-{kind}.json'
    data=json.loads(path.read_text())['runs'][key]
    row=dict(data['best'].get('interior',data['best'].get('continuation')))
    axes=tuple(tuple(a) for a in (*data['left'],*data['right']))
    k=len(data['left'])
    n=len(axes)
    raw=list(map(str,row['parameters']))
    b=abs(axes[k][0])
    if key.endswith(',0'):
        raw[n+1]=str(-Decimal(b)*Decimal(raw[n]))
    row['parameters']=raw
    model=Diagram('horizon time projection '+kind+' '+key,axes[:k],axes[k:])
    data,box=certify(model,row)
    lengths=[*data['lengths'][0][:k],*data['lengths'][0][k+1:]]
    h=data['lengths'][0][k]
    j,w2,*jumps=box
    r=arb(raw[n+1])/arb(raw[n])
    rods=[Axis(v,complement(v),lengths[i],*jumps[2*i:2*i+2]) for i,v in enumerate(axes)]
    return GeneralRodSystem(rods[:k],rods[k:],(j,r*j),((1-h)/j-r*w2,w2))


def check_projection(model,check,on_sheet):
    H=model.horizon
    d,Y=model.z[H-1:H+1]
    h=Y-d
    j1,j2=model.spins
    hull=np.array([-j2,j1,0],dtype=object)
    v=model.rods[H-1].inverse[2,1:]
    sigma_squared=(j1*j1+j2*j2)/sum(int(a)**2 for a in v)
    J=v[0]*j1+v[1]*j2
    if on_sheet:
        check(J)
    for i in model.axis_corners():
        x=model.z[i]
        left=i<H-1
        side='left' if left else 'right'
        measure=model.time_measure('right' if left else 'left')[i if left else i-H][1]
        P=model.pressure(x,side)
        R=(1 if left else -1)*model.adapted(H,x,i)
        proj=hull@R@hull
        check(proj-(x-Y)**2*(x-d)**2*measure*P)
        if on_sheet:
            native=(1 if left else -1)*mixed(model,H-1 if left else H+1,H-1 if left else H+1,x,i)
            check(sigma_squared*native-((Y-x) if left else (x-d))**2*measure*P)
    for tau in ([sp.Symbol('t')] if check is check_sympy else [arb(1)/7,arb(2)/3]):
        y=d+h*tau
        p,q=model.adapted(0,y)[0,0],model.adapted(len(model.rods)-1,y)[0,0]
        native=model.adapted(H,y)
        twist=np.array([[1,0,-tau*j1],[0,1,-tau*j2]],dtype=object)
        gram=-twist@native@twist.T
        det=gram[0,0]*gram[1,1]-gram[0,1]*gram[1,0]
        scale=tau*(1-tau)
        defect=sum((d-x)*(Y-x)*a/(y-x) for x,a in model.time_measure('right') if x<d)
        defect+=sum((x-Y)*(x-d)*b/(x-y) for x,b in model.time_measure('left') if x>Y)
        check(det-h**2*scale**2*(2-p-q))
        check(det-scale*(1-defect))
        lhs=-(hull@native@hull)
        check(lhs-(y-d)**2*(y-Y)**2*(p*q-1))
    if on_sheet and model.left_axes and model.right_axes:
        A=[(d-x,a) for x,a in model.time_measure('right') if x<d]
        B=[(x-Y,b) for x,b in model.time_measure('left') if x>Y]
        CL=1+sum(a for _,a in A)
        CR=1+sum(b for _,b in B)
        p=model.endpoint_residues()
        Dplus,Rminus=-2*p[2*(H-1)],2*p[2*H+1]
        check(sigma_squared*Rminus-h*CL*(CR-h+h*sum(b/t for t,b in B)))
        check(sigma_squared*Dplus-h*CR*(CL-h+h*sum(a/s for s,a in A)))


if __name__=='__main__':
    Q=sp.Rational
    for model,on in [(balanced_ring(Q(1,2),Q(25,12)),True),
                     *((two_spin_control(i,j),False) for i in (-1,1) for j in (-1,1)),
                     (alternating([Q(1,3),Q(2,5)],[Q(5,9)]),True)]:
        check_projection(model,check_sympy,on)
    for kind,key,on in [('two','2,-1,0',True),('three','1,-1,0',True),
                        ('two','1,-1,1',False)]:
        check_projection(control(kind,key),check_arb,on)
    print('Both horizon cofactor identities and the ordinary squared projections passed.')
