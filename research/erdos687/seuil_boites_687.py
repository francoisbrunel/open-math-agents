"""Exact maximum volume of a box with no cover of [1,H], for x <= 11."""
from fractions import Fraction
from itertools import product
from math import prod

import numpy as np


def failure_volume(primes, height):
    # For each prefix of allowed lists, store all final residues with
    # at least one successful completion. Bitwise union over sublists
    # gives the exact existential quantifier over prefix assignments.
    head, last = primes[:-1], primes[-1]
    dimensions = tuple(1 << p for p in head)
    possible = np.zeros(dimensions, dtype=np.uint16)
    for profile in product(*(range(p) for p in head)):
        holes = [n for n in range(1, height + 1)
                 if all(n % p != r for p, r in zip(head, profile))]
        required = {n % last for n in holes}
        if len(required) < 2:
            index = tuple(1 << r for r in profile)
            possible[index] = ((1 << last) - 1 if not required
                               else 1 << next(iter(required)))
    sizes = np.ones(dimensions, dtype=np.int64)
    for axis, p in enumerate(head):
        blocks = np.moveaxis(possible, axis, 0)
        for bit in range(p):
            step = 1 << bit
            for lo in range(0, 1 << p, 2 * step):
                blocks[lo + step:lo + 2 * step] |= blocks[lo:lo + step]
        shape = [1] * len(head)
        shape[axis] = 1 << p
        sizes *= np.array([v.bit_count() for v in range(1 << p)]).reshape(shape)
    free = np.array([last - v.bit_count() for v in range(1 << last)])
    volumes = sizes * free[possible]
    index = tuple(map(int, np.unravel_index(np.argmax(volumes), dimensions)))
    last_list = ((1 << last) - 1) ^ int(possible[index])
    return Fraction(int(volumes[index]), prod(primes)), index + (last_list,)


if __name__ == "__main__":
    for primes in [(2,), (2, 3), (2, 3, 5), (2, 3, 5, 7), (2, 3, 5, 7, 11)]:
        single = prod(Fraction(p - 1, p) for p in primes)
        first = None
        for height in range(1, prod(primes) + 1):
            vol, lists = failure_volume(primes, height)
            assert vol >= single
            if first is None and vol > single:
                first = height, vol, lists
            if vol == 1:
                break
        print(f"x={primes[-1]} Y={height-1} single={single} "
              f"first_larger={first[0]} volume={first[1]} masks={first[2]}")
