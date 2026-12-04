"""Find the largest reciprocal-prime agreement with a bounded rational center."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

from elimination_terminale_687 import read_witness


def candidates(anchor, weights, length, max_denominator, minimum=0):
    for denominator in range(1, max_denominator + 1):
        limit = length * denominator
        scores = [0] * (limit + 1)
        for p, weight in weights.items():
            if denominator % p:
                first = denominator * (anchor % p) % p
                for numerator in range(first, limit + 1, p):
                    scores[numerator] += weight
        for numerator, score in enumerate(scores):
            if score >= minimum and gcd(numerator, denominator) == 1:
                yield score, numerator, denominator


def scan(source, length, cutoff, top, max_denominator, pair=False):
    anchor, primes = read_witness(source)
    band = [p for p in primes if cutoff < p <= top]
    if not band or length < 1 or max_denominator < 1:
        raise ValueError("a nonempty prime band and positive search bounds are required")
    scale = prod(band)
    weights = {p: scale // p for p in band}

    def matches(b, d):
        return frozenset(p for p in band if (d * anchor - b) % p == 0)

    def peak(w):
        return max(candidates(anchor, w, length, max_denominator), key=lambda v: v[0])

    best, b, d = peak(weights)
    first = matches(b, d)
    centers = [Fraction(b, d)]
    assert best == sum(weights[p] for p in first)
    selected = first
    if pair:
        second, b2, d2 = peak({p: w for p, w in weights.items() if p not in first})
        centers.append(Fraction(b2, d2))
        selected |= matches(b2, d2)
        lower = best + second
        # Either member of an improving pair must contribute more
        # than lower - best on its own. Equal scores cannot improve it.
        eligible = sorted(candidates(anchor, weights, length, max_denominator,
                                     minimum=lower-best+1), reverse=True)
        data = [(v, Fraction(b,d), matches(b,d)) for v,b,d in eligible]
        best = lower
        for i, (v, f, left) in enumerate(data):
            if 2*v <= best:
                break
            for j in range(i+1, len(data)):
                w, g, right = data[j]
                if v+w <= best:
                    break
                score = v+w-sum(weights[p] for p in left & right)
                if score > best:
                    best, centers, selected = score, [f,g], left | right
    assert best == sum(weights[p] for p in selected)
    return centers, Fraction(best, sum(weights.values())), sorted(selected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("length", type=int)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("top", type=int)
    parser.add_argument("max_denominator", type=int)
    parser.add_argument("--pair", action="store_true")
    args = parser.parse_args()
    centers, fraction, primes = scan(**vars(args))
    print(f"Centers {', '.join(map(str, centers))}, agreement {float(fraction):.12%}, primes {primes}")
