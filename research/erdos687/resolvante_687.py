"""Polynomial Volterra resolvent for the exact ordered cubic omission bound.

Variables in the kernel are S,h,a,b,c. Integrating c,b,a in this order
leaves the initial sum S and the upper cutoff h. The signed term can be
recovered separately from the parity of the number of preceding variables.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from integrale_renouvellement_687 import integrate_inner


def term(value=1, **powers):
    return [(tuple(powers.get(v,0) for v in ('S','h','a','b','c')), F(value))]


def cubic_kernel():
    source = term(S=1)
    mean = term(S=1) + term(h=1) + term(-1,a=1)
    variance = term(F(1,2),h=2) + term(F(-1,2),a=2)
    upper = term(a=1) + term(b=1) + term(2,c=1)
    lower = term(2,a=1)
    density = term(F(1,12),h=1,a=-2,b=-1,c=-2)
    out = defaultdict(F)
    def add(*factors):
        for monomials in product(*factors):
            exp = tuple(sum(m[0][i] for m in monomials) for i in range(5))
            value = F(1)
            for _, v in monomials:
                value *= v
            out[exp,0] += value
    for sign, window in [(1,upper),(-1,lower)]:
        add(term(sign), density, window, window, window)
        add(term(3*sign), density, mean, window, window)
        add(term(3*sign), density, mean, mean, window)
        add(term(3*sign), density, variance, window)
    return {k: v for k, v in out.items() if v}


def derivative(poly):
    result = defaultdict(F)
    for (powers, log), value in poly.items():
        p = powers[-1]
        key = powers[:-1]+(p-1,)
        result[key,log] += p*value
        if log:
            result[key,log-1] += log*value
    return result


def shifted_over_x(poly):
    from math import comb
    result = defaultdict(F)
    for ((s,h),log), value in poly.items():
        for i in range(s+1):
            result[(i,h+s-i-1),log] += comb(s,i)*value
    return result


def reduction():
    stages = [cubic_kernel()]
    for _ in range(3):
        stages.append(integrate_inner(stages[-1]))
    # On the diagonal h=a there are no prefix variables.
    diagonal = defaultdict(F)
    for ((s,h,a),log), value in stages[-2].items():
        diagonal[(s,h+a),log] += value
    resid = derivative(stages[-1])
    for p in [shifted_over_x(stages[-1]), diagonal]:
        for k,v in p.items():
            resid[k] -= v
    assert not any(resid.values()), "Volterra identity failed"
    return stages


if __name__ == '__main__':
    stages = reduction()
    at_two = defaultdict(F)
    for ((s,h),log), value in stages[-1].items():
        if not s:
            at_two[log] += value*F(2)**h
    print('Unsigned cubic tail in powers of log 2:', dict(sorted(at_two.items())))
