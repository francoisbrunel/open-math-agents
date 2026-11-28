"""Find two-centre covers of all the integers strictly between their centres."""
from functools import lru_cache
from math import gcd


@lru_cache(maxsize=None)
def prime_factors(n):
    d = 2
    factors = []
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return tuple(factors)


def solve(clauses, assignment):
    while True:
        if not clauses:
            return assignment
        smallest = min(clauses, key=len)
        if not smallest:
            return None
        lit = smallest[0]
        if len(smallest) > 1:
            break
        assignment = assignment | {lit}
        clauses = [tuple(v for v in c if v != -lit) for c in clauses if lit not in c]
    for v in (lit, -lit):
        shorter = [tuple(w for w in c if w != -v) for c in clauses if v not in c]
        model = solve(shorter, assignment | {v})
        if model is not None:
            return model
    return None


def clauses_for(d):
    return [prime_factors(j) + tuple(-p for p in prime_factors(d - j))
            for j in range(1, d) if gcd(j, d) == 1]


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    for d in range(2, args.limit + 1):
        clauses = clauses_for(d)
        model = solve(clauses, set())
        if model is not None:
            assert all(any(v in model for v in clause) for clause in clauses)
            print("distance", d, "positive rows", sorted(v for v in model if v > 0))
            break
    else:
        print("every distance from 2 through", args.limit, "forces an interior witness")
