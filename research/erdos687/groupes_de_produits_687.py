"""Check shared prime labels on translated complete graphs of prime products."""

from itertools import combinations, product
from math import comb, isqrt


def primes_between(lo, hi):
    return [p for p in range(lo + 1, hi + 1)
            if all(p % n for n in range(2, isqrt(p) + 1))]


def check(vertices, primes, shifts, origin, scale):
    edges = list(combinations(vertices, 2))
    assert all((u*v-origin) % scale == 0 for u, v in edges)
    assert all(scale % p for p in primes)
    groups = [{edge: (edge[0]*edge[1]-origin)//scale + t for edge in edges}
              for t in shifts]
    sites = {n for group in groups for n in group.values()}
    assert len(sites) == len(groups)*len(edges)
    for p in primes:
        stars = [set(n for edge, n in group.items() if p in edge)
                 for group in groups] if p in vertices else []
        rows = {}
        for n in sites:
            rows.setdefault(n % p, set()).add(n)
        assert {frozenset(row) for row in rows.values() if len(row) > 1} == {
            frozenset(star) for star in stars}

    r, k = len(vertices), len(primes)
    assert set(vertices) <= set(primes)
    def misses(counts):
        return max(0, sum(comb(r-s, 2) for s in counts) - (k-sum(counts)))

    # All nonstar rows are singletons. A vertex can star in only one group.
    counts = min((s for s in product(range(r+1), repeat=len(groups))
                  if sum(s) <= min(r, k)), key=misses)
    assignments = {}
    offset = 0
    for group, count in zip(groups, counts):
        for p in vertices[offset:offset+count]:
            assignments[p] = next(n % p for edge, n in group.items() if p in edge)
        offset += count
    remaining = sorted(n for n in sites if all(n % p != a for p, a in assignments.items()))
    free = [p for p in primes if p not in assignments]
    assignments.update((p, n % p) for p, n in zip(free, remaining))
    holes = sorted(n for n in sites if all(n % p != a for p, a in assignments.items()))
    assert len(holes) == misses(counts)
    print(f"{len(sites)} sites, range {min(sites)}..{max(sites)}, "
          f"{k} primes, exact maximum {len(sites)-len(holes)}, "
          f"star counts {counts}, uncovered {holes}")
    return len(sites)-len(holes)


if __name__ == "__main__":
    assert check([1193, 1201, 1217], primes_between(1187, 1223),
                 [1, 2, 3], 1193*1201, 8) == 8
    assert check([1223, 1217, 1213, 1201, 1193, 1097], primes_between(1059, 1223),
                 [0, 65, 830], 1097**2, 2) == 44
