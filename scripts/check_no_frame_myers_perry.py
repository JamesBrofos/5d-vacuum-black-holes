"""Check the three physical rod completions of Myers–Perry over Q(p,q,t)."""
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

field = QQ.frac_field("p", "q", "t")
p, q, t = field.gens

def matrix(rows):
    return DomainMatrix.from_list(rows, field)

def trans(matrix_value):
    return matrix_value.transpose()

def rank_one(entries):
    column = matrix([[entry] for entry in entries])
    return column * trans(column)

A = (1 - q*q) / (1 - p*p*q*q)
B = (1 - p*p) / (1 - p*p*q*q)
s, D, a, b = A*B, A+B-1, p*A, q*B
y, u = D*t, 1-t
left, horizon, right = B-y, B*u+A*t, A+y-D

I = matrix([[1,0,0], [0,1,0], [0,0,1]])
H = matrix([[-p,-q,1], [1,0,0], [0,1,0]])
S = matrix([[1,0,0], [0,0,1], [0,1,0]])
C = matrix([[-1,0,0], [0,1,0], [0,0,-1]])

def X(basis, v, d):
    core = matrix([[-1,0,v[0]], [0,-1,v[1]], [0,0,d]])
    return basis * core * basis.inv()

def completion(block, v):
    first, second = block.to_list()
    extended = matrix([first+[0], second+[0], [0,0,0]])
    return -extended - rank_one([*v, 1]).scalarmul(1 / block.det())

P = X(I, (q,-a*q), y).inv() * X(H, (0,0), y)
T = X(H, (a,b), y-D).inv() * X(S, (-p,b*p), y-D)
KL = matrix([[-1,0], [0,A-y]]) + rank_one([1,-a]).scalarmul(1/left)
KH = matrix([[A*u,0], [0,B*t]]) + rank_one([a*u,b*t]).scalarmul(1/horizon)
KR = matrix([[-1,0], [0,B+y-D]]) + rank_one([1,-b]).scalarmul(1/right)
vL = (b/left, -a*b/left)
vH = (a-s*p*u*u/horizon, s*q*t*t/horizon)
vR = (-a/right, a*b/right)

assert (C*P*T - trans(C*P*T)).is_zero_matrix
checks = [
    (I, -C*trans(P*T), KL, vL),
    (H, -P.inv()*C*trans(T), KH, vH),
    (S, -T.inv()*P.inv()*C, KR, vR),
]
for basis, common, block, twist in checks:
    native = basis.inv() * common * trans(basis.inv())
    assert (native - completion(block, twist)).is_zero_matrix
print("PASS: Myers–Perry physical completions and global symmetry for arbitrary spins")
