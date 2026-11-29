"""Exact full-period conditioning threshold and truncated-square certificate."""
from fractions import Fraction
from itertools import accumulate
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path


def primes_up_to(x):
    return [p for p in range(2, x + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def reciprocal_rank(primes):
    tail = sum((Fraction(1, p) for p in primes), Fraction(0))
    for k in range(len(primes) + 1):
        if tail < 1:
            return k
        tail -= Fraction(1, primes[k])


def truncated_energy(primes, degree):
    # e_j are elementary symmetric sums in the odds 1/(p-1).
    e = [Fraction(1)] + [Fraction(0)] * degree
    for p in primes:
        for j in range(degree, 0, -1):
            e[j] += e[j - 1] / (p - 1)
    loss = Fraction(0)
    for p in primes:
        without = Fraction(1)
        for j in range(1, degree + 1):
            without = e[j] - without / (p - 1)
        loss += without / p
    return loss - sum(e)


def direct(primes, degree):
    # Independent check of the diagonal expression by all hit/miss patterns.
    total = Fraction(0)
    for bits in product((0, 1), repeat=len(primes)):
        c = [Fraction(1)] + [Fraction(0)] * degree
        for p, hit in zip(primes, bits):
            value = Fraction(-1) if hit else Fraction(1, p - 1)
            for j in range(degree, 0, -1):
                c[j] += value * c[j - 1]
        probability = prod(Fraction(1 if hit else p - 1, p) for p, hit in zip(primes, bits))
        total += probability * (sum(bits) - 1) * sum(c) ** 2
    return total


def profile_test(record, heights, degree):
    primes = primes_up_to(record["x"])
    sites = [[] for _ in range(max(heights) + 1)]
    for p, a in zip(primes, record["residues"], strict=True):
        for n in range(a or p, len(sites), p):
            sites[n].append(p)
    # Start with the all-miss polynomial prod_p(p-1+t).
    baseline = [1] + [0] * degree
    for p in primes:
        for j in range(degree, 0, -1):
            baseline[j] = (p - 1) * baseline[j] + baseline[j - 1]
        baseline[0] *= p - 1
    at_zero = list(accumulate(baseline))
    stat = [0] * (degree + 1)
    holes = 0
    for n in range(1, len(sites)):
        hits = sites[n]
        if len(hits) != 1:
            poly = baseline.copy()
            for p in hits:
                # Replace (1+t/(p-1)) by (1-t), keeping the original
                # integer denominator prod_p(p-1) for every site.
                prev = poly[0]
                for j in range(1, degree + 1):
                    q, remainder = divmod(prev, p - 1)
                    assert remainder == 0
                    carry = poly[j] - q
                    poly[j] = carry - prev
                    prev = carry
            for j, value in enumerate(accumulate(poly)):
                stat[j] += (1 - len(hits)) * value ** 2
        holes += not hits
        if n in heights:
            bounds = [Fraction(num, den ** 2) for num, den in zip(stat, at_zero)]
            assert all(b <= holes for b in bounds)
            positive = next((j for j, b in enumerate(bounds) if b > 0), None)
            exact = next((j for j, b in enumerate(bounds) if holes - 1 < b), None)
            print(f"H={n}, holes={holes}, first positive={positive}, "
                  f"first ceiling reaches hole count={exact}")


if __name__ == "__main__":
    for x in (7, 13, 31, 101, 523, 1223):
        primes = primes_up_to(x)
        degree = next(d for d in range(len(primes) + 1) if truncated_energy(primes, d) < 0)
        if x <= 13:
            assert all(direct(primes, d) == truncated_energy(primes, d)
                       for d in range(len(primes) + 1))
        print(f"x={x}: first failing literal depth={reciprocal_rank(primes)}, "
              f"first negative truncated square degree={degree}")
    path = Path(__file__).with_name("Couverture1223_5261.json")
    profile_test(json.loads(path.read_text())["200"], {5261, 5262, 5500, 6000, 10000}, 20)
