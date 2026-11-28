"""Exact grid-window occupancy over a complete cycle of nonzero periods."""

import argparse
from collections import Counter
from functools import cache
from math import gcd, isqrt


@cache
def rough_capacity(period, vertical_step, length):
    return max(
        sum(gcd(start + index * vertical_step, period) == 1 for index in range(length))
        for start in range(period)
    )


def direction_histogram(rows, width, modulus, prime):
    """Start every direction in a window and include the singleton periods."""
    histogram = Counter({1: prime - 1})
    for u in range(1, rows):
        for v in range(1, width):
            if gcd(u, v) != 1:
                continue
            length = 1 + min((rows - 1) // u, (width - 1) // v)
            count = rough_capacity(modulus, v, length)
            # Opposite vertical signs have identical capacity by reflection.
            histogram[1] -= 2
            histogram[count] += 2
    return +histogram


def brute_histogram(rows, width, modulus, prime, early_shift=0):
    histogram = Counter()
    for h in range(1, prime):
        period = modulus * (prime + h)
        best = 0
        # Moving the window by modulus translates all prime residues,
        # preserving the maximum, so one full cycle of starts suffices.
        for start in range(1, modulus + 1):
            columns = [r for r in range(start, start + width) if gcd(r - early_shift, modulus) == 1]
            loads = Counter((period * j + r) % prime for j in range(rows) for r in columns)
            best = max(best, max(loads.values(), default=0))
        histogram[best] += 1
    return histogram


def verify(rows, width, modulus, prime):
    predicted = direction_histogram(rows, width, modulus, prime)
    for early_shift in {0, modulus // 2}:
        assert predicted == brute_histogram(rows, width, modulus, prime, early_shift)
    raw = direction_histogram(rows, width, 1, prime)
    assert raw == brute_histogram(rows, width, 1, prime)
    first = sum((n - 1) * freq for n, freq in raw.items())
    second = sum((n - 1) ** 2 * freq for n, freq in raw.items())
    assert first == 2 * (rows - 1) * (width - 1)
    assert second == 2 * sum(2 * gcd(u, v) - 1 for u in range(1, rows) for v in range(1, width))
    return predicted, first, second


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=8)
    parser.add_argument("--width", type=int, default=14)
    parser.add_argument("--modulus", type=int, default=30)
    parser.add_argument("--prime", type=int, default=227)
    args = parser.parse_args()
    if min(args.rows, args.width, args.modulus) < 1 or args.prime <= 2 * args.rows * args.width:
        parser.error("positive dimensions and a prime above twice the window area are required")
    if gcd(args.modulus, args.prime) > 1 or any(args.prime % d == 0 for d in range(2, isqrt(args.prime) + 1)):
        parser.error("the final modulus must be prime and coprime to the early modulus")
    hist, first, second = verify(args.rows, args.width, args.modulus, args.prime)
    print(f"Sieved histogram {dict(sorted(hist.items()))}; raw excess sums {first}, {second}")
