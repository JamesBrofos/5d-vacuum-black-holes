"""Independent rational interval proof of the weighted terminal inequality on its full domain."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt


def sqrt_down(value):
    scale = 1 << 48
    return Q(isqrt((value.numerator * scale**2) // value.denominator), scale)


def defect_upper(box):
    (yl, yh), (vl, vh), (tl, th) = box
    vh, th = min(vh, 1-yl), min(th, 1-yl)
    if vl > vh or tl > th:
        return None
    ulo, uhi = vl*tl, vh*th
    klo, khi = vl*(1-yh), vh*(1-yl)
    c_bound = min(1/((1+yl)*(1+sqrt_down(1-khi))**2), (1-klo)/2)
    denominator = 1-yh**2-th**2*(1-vl**2*yl**2)
    d_bound = 1/(2*(1-yh))
    if denominator > 0:
        d_bound = min(d_bound, yh/denominator)
    if tl*(1-uhi) > 0:
        d_bound = min(d_bound, c_bound/(tl*(1-uhi)))
    C = d_bound*(1-ulo)
    if tl > 0:
        C = min(C, c_bound/tl)
    c = min(c_bound, th*C)
    m_squared = C/(1+yl*C)
    angular_loss = (1-uhi)/(1+vh*th**2)
    w = 1-yl*(1-uhi)*angular_loss
    m = min(1, sqrt_down(min(Q(1),m_squared)) + Q(1,1 << 48))
    bracket = m_squared+d_bound*uhi*(w+4*c*c)-angular_loss
    return khi*(1-yl*(1-uhi))*max(0,bracket)-(1-m)**2


def prove():
    initial = ((Q(0),Q(1,2)), (Q(0),Q(1)), (Q(0),Q(1)))
    cells = [(initial,0)]
    stats = Counter()
    largest = -1
    while cells:
        box,depth = cells.pop()
        stats["examined"] += 1
        stats["maximum depth"] = max(depth,stats["maximum depth"])
        defect = defect_upper(box)
        if defect is None:
            stats["empty"] += 1
        elif defect < 0:
            stats["negative"] += 1
            largest = max(largest,defect)
        else:
            if depth >= 36:
                raise AssertionError(f"Unresolved cell {box}")
            index = max(range(3),key=lambda i:(box[i][1]-box[i][0])*(2 if i == 0 else 1))
            lo,hi = box[index]
            midpoint = (lo+hi)/2
            for half in ((lo,midpoint),(midpoint,hi)):
                cells.append((box[:index]+(half,)+box[index+1:],depth+1))
    assert stats["examined"] == 2*(stats["empty"]+stats["negative"])-1
    print(dict(stats), "strict certified upper bound on RHS minus LHS", largest)


if __name__ == "__main__":
    prove()
