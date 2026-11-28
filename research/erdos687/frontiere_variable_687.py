"""Signed correction at any harmonic cutoff 1 <= h <= 3.

The outer symbolic variable is h. Each remaining variable ranges from
1 to its left neighbour. Coefficients of the final Laurent polynomial
multiply h**j * log(h)**k.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from integrale_renouvellement_687 import integrate_inner


def at_cutoff(degree, shift=F(0)):
    """First-omission contribution at depth 1, 2, or summed depths >= 3."""
    size = degree + 1
    def monomial(coefficient=1, **powers):
        variables = ('h',) + ('a', 'b', 'c')[-degree:]
        return [(tuple(powers.get(x, 0) for x in variables), F(coefficient))]

    def multiply(*factors):
        for terms in product(*factors):
            powers = tuple(sum(term[0][i] for term in terms) for i in range(size))
            coefficient = F(1)
            for _, factor in terms:
                coefficient *= factor
            yield powers, coefficient

    kernel = defaultdict(F)
    def add(*factors):
        for powers, coefficient in multiply(*factors):
            kernel[powers, 0] += coefficient

    common = dict.fromkeys(('a', 'b', 'c')[-degree:], -1)
    common['c'] = -2
    density = monomial(**common)
    if degree == 1:
        upper = monomial(2, c=1) + monomial(shift)
        add(density, monomial(F(1,3), h=-2), upper, upper, upper)
    else:
        upper = monomial(b=1) + monomial(2, c=1) + monomial(shift)
        lower = monomial(h=1)
        masses = [monomial(), [], []]
        odd = monomial()
        if degree == 3:
            upper += monomial(a=1)
            lower = monomial(2, a=1) + monomial(shift)
            masses = [
                monomial(h=1, a=-1),
                monomial(h=2, a=-1) + monomial(-1, h=1),
                monomial(F(3,2), h=3, a=-1)
                + monomial(-2, h=2) + monomial(F(1,2), h=1, a=1),
            ]
            odd = monomial(F(1,2), h=1, a=-1) + monomial(F(-1,2), a=1, h=-1)
        for expression, sign in [(upper, 1), (lower, -1)]:
            for power, factor in [(3, F(1,3)), (2, 1), (1, 1)]:
                add(density, monomial(sign*factor, h=-2),
                    masses[3-power], *([expression]*power))
            add(density, monomial(-sign), odd, expression)
    for _ in range(degree):
        kernel = integrate_inner(kernel)
    return kernel


def signed_integral(shift=F(0)):
    result = defaultdict(F, {((0,),0): F(8,3)})
    for depth in (1, 2, 3):
        for key, value in at_cutoff(depth, shift).items():
            result[key] -= value
    return {key: val for key, val in sorted(result.items()) if val}


if __name__ == '__main__':
    print(signed_integral())
