"""Exact full-period energies for a truncated product in the prime hit indicators."""

from fractions import Fraction
from itertools import product

from extensions_semences_687 import first_primes


def energies(primes, degree):
    # layers[j] is sum of prod 1/(p-1) over j-subsets; missing[j] is
    # the same sum weighted by the reciprocal mass outside the subset.
    layers = [Fraction(1)] + [Fraction(0)] * degree
    missing = [Fraction(0)] * (degree + 1)
    for p in primes:
        odds, hit = Fraction(1, p - 1), Fraction(1, p)
        for j in range(degree, -1, -1):
            missing[j] += hit * layers[j]
            if j:
                missing[j] += odds * missing[j - 1]
                layers[j] += odds * layers[j - 1]
    total = Fraction(0)
    result = []
    for layer, flux in zip(layers, missing):
        total += layer
        result.append((total, flux))
    return result


def direct(primes, degree):
    result = [Fraction(0), Fraction(0)]
    for bits in product((0, 1), repeat=len(primes)):
        law = Fraction(1)
        coeff = [Fraction(1)] + [Fraction(0)] * degree
        for p, bit in zip(primes, bits):
            law *= Fraction(1 if bit else p - 1, p)
            centered = Fraction(1 - p * bit, p - 1)
            for j in range(degree, 0, -1):
                coeff[j] += centered * coeff[j - 1]
        term = law * sum(coeff)**2
        result[0] += term
        result[1] += sum(bits) * term
    return tuple(result)


if __name__ == "__main__":
    small = first_primes(5)
    for d, pair in enumerate(energies(small, 5)):
        assert pair == direct(small, d)
    for count in (5, 25, 200, 1000):
        primes = first_primes(count)
        pairs = energies(primes, 8)
        degree = next(d for d, (norm, energy) in enumerate(pairs) if energy < norm)
        norm, energy = pairs[degree]
        print(f"x={primes[-1]}: first truncated square with negative localizer has "
              f"degree {degree}, normalized energy {(float(energy/norm)):.7f}.")
