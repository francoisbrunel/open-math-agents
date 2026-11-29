"""Exact finite replays of the graded one-site moment construction."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def subsets(rows, order=None):
    rows = tuple(rows)
    for k in range(1 + (len(rows) if order is None else min(order, len(rows)))):
        for group in combinations(rows, k):
            yield frozenset(group)


def truncated(u, order):
    """Invert the independent moments of orders 0..order on bounded-size masks."""
    return {
        a: prod(u[i] for i in a) * sum(
            (-1)**len(b) * prod(u[i] for i in b)
            for b in subsets(u.keys() - a, order - len(a)))
        for a in subsets(u, order)
    }


def moment(law, test):
    return sum(v for mask, v in law.items() if test <= mask)


def no_empty(u):
    """Mix the nonempty part of the product law with singleton masses."""
    base = truncated(u, len(u))
    low = 1 - base.pop(frozenset())
    high = sum(u.values())
    assert low < 1 <= high
    mix = (1 - low) / (high - low)
    return {
        a: (1-mix)*w + (mix*u[next(iter(a))] if len(a) == 1 else 0)
        for a, w in base.items()
    }


def test_table():
    small = dict.fromkeys(range(3), Q(1, 3))
    large = dict.fromkeys(range(3, 9), Q(1, 12))
    base = truncated(small, len(small))
    # Same singleton marginals as base, with an enlarged empty atom.
    tilt = {frozenset(): Q(2, 3), frozenset(small): Q(1, 3)}
    joint = {}
    for a, mass in base.items():
        r = {p: u*tilt.get(a, 0)/mass for p, u in large.items()}
        block = truncated(r, len(r)) if a else no_empty(r)
        for b, conditional in block.items():
            joint[a | b] = mass * conditional
    assert sum(joint.values()) == 1 and min(joint.values()) >= 0
    assert joint.get(frozenset(), 0) == 0
    for s in subsets(small):
        assert moment(joint, s) == prod(small[q] for q in s)
        if len(s) <= 1:
            for p in large:
                assert moment(joint, s | {p}) == large[p]*prod(small[q] for q in s)
    for b in subsets(large):
        if len(b) >= 2:
            for a, mass in base.items():
                actual = sum(v for mask, v in joint.items() if mask.intersection(small) == a and b <= mask)
                bound = mass * prod(large[p]*tilt.get(a, 0)/mass for p in b)
                assert actual <= bound
    return len(joint)


if __name__ == "__main__":
    u = {p: Q(1, p) for p in (11, 13, 17, 19, 23, 29)}
    for k in range(1, 1+len(u)):
        law = truncated(u, k)
        assert sum(law.values()) == 1 and min(law.values()) >= 0
        for t in subsets(u):
            assert moment(law, t) == (prod(u[p] for p in t) if len(t) <= k else 0)
    print("Six truncation orders and all their moments checked")
    print(test_table(), "joint atoms evaluated in the two-band coupling")
