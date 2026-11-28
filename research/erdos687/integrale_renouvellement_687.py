"""Evaluate the full signed omission integral by exact Laurent antiderivatives."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial


def factor_power(terms, degree):
    """Expand a short power of a three-variable Laurent polynomial."""
    out = defaultdict(F)
    for factors in product(terms, repeat=degree):
        exponents = tuple(sum(term[0][i] for term in factors) for i in range(3))
        coefficient = F(1)
        for _, value in factors:
            coefficient *= value
        out[exponents] += coefficient
    return out.items()


def distribute(out, weight, *polys):
    for factors in product(*polys):
        exponents = tuple(sum(term[0][i] for term in factors) for i in range(3))
        coefficient = F(weight)
        for _, value in factors:
            coefficient *= value
        out[exponents] += coefficient


def primitive(power, logs):
    """Antiderivative of x^power (log x)^logs for x>0."""
    if power == -1:
        yield 0, logs + 1, F(1, logs + 1)
        return
    for j in range(logs + 1):
        yield power + 1, logs-j, F((-1)**j * factorial(logs),
                                   factorial(logs-j) * (power+1)**(j+1))


def integrate_inner(poly):
    """Integrate the last variable from 1 to its predecessor (outer bound 2)."""
    out = defaultdict(F)
    for (exponents, logs), coefficient in poly.items():
        for power, new_logs, scale in primitive(exponents[-1], logs):
            rest = exponents[:-1]
            value = scale * coefficient
            if rest:
                out[rest[:-1] + (rest[-1] + power,), new_logs] += value
            else:
                out[(), new_logs] += value * F(2)**power
            if new_logs == 0:
                out[rest, 0] -= value
    return {key: value for key, value in out.items() if value}


def summed_kernel():
    a, b, c = (1,0,0), (0,1,0), (0,0,1)
    upper, lower = [(a,1),(b,1),(c,2)], [(a,2)]
    # The prefix masses are 2/a, (2/a)(2-a), and
    # (2/a)((2-a)^2+(4-a^2)/2). The odd mass is 1/a-a/4.
    masses = [
        [((-1,0,0),2)],
        [((-1,0,0),4),((0,0,0),-2)],
        [((-1,0,0),12),((0,0,0),-8),(a,1)],
    ]
    odd = [((-1,0,0),1),(a,-F(1,4))]
    out = defaultdict(F)
    for deg, coeff in [(3,F(1,12)), (2,F(1,4)), (1,F(1,4))]:
        for window, sign in [(upper,1), (lower,-1)]:
            distribute(out, sign*coeff, masses[3-deg], factor_power(window,deg))
    for window, sign in [(upper,-1), (lower,1)]:
        distribute(out, sign, odd, window)
    # Scheduled integration order is c, then b, then a. The common
    # factor is (abc^2)^(-1), including the outside factor of 1/c.
    return {((i-1,j-1,k-2),0): v for (i,j,k),v in out.items() if v}


def exact_integral():
    poly = summed_kernel()
    for _ in range(3):
        poly = integrate_inner(poly)
    # I_full = 8/3; L1 = 1; L2 = -35/36 - log(2)^2 + 3 log(2).
    coeffs = defaultdict(F, {0:F(8,3)-1+F(35,36), 1:-F(3), 2:F(1)})
    for (_, logs), value in poly.items():
        coeffs[logs] -= value
    return {degree: value for degree,value in sorted(coeffs.items()) if value}


if __name__ == "__main__":
    print("Coefficients of I in increasing powers of log(2):")
    print(exact_integral())
