"""Replay the exact bounded-test and large-divisor identities over whole wheels."""
from fractions import Fraction
from math import comb, prod

from rangs_multiplicites_687 import primes_up_to


def coefficient(order, degree, t):
    return (-1) ** order * sum(comb(order, j) * t ** j * (1 - t) ** (order - j)
                               for j in range(min(degree, order) + 1))


def frequency_variance(primes, divisors, h, t):
    """Variance of the order-one statistic, grouped by exact conductor."""
    variance = Fraction(0)
    envelope = Fraction(0)
    for q, _ in divisors:
        if q == 1:
            continue
        mean_factor = prod((t - 1) / p if q % p == 0 else 1 + (t - 1) / p
                           for p in primes)
        slope = sum(1 / (t - 1) if q % p == 0 else 1 / (p + t - 1)
                    for p in primes)
        weight = mean_factor * (1 - t * slope)
        energy = 0
        for d, _ in divisors:
            if q % d == 0:
                blocks, tail = divmod(h, d)
                pairs = tail * (blocks + 1) ** 2 + (d - tail) * blocks ** 2
                mobius = (-1) ** sum((q // d) % p == 0 for p in primes)
                energy += mobius * d * pairs
        assert 0 <= energy <= (h % q) * (q - h % q)
        variance += weight ** 2 * energy
        envelope += q * weight ** 2
    assert variance <= h * envelope
    return variance


def verify(x, degree, t, heights):
    primes = primes_up_to(x)
    period = prod(primes)
    reserve = len(primes_up_to(2 * x)) - len(primes)
    cut = reserve // 4
    divisors = [(1, 0)]
    for p in primes:
        divisors += [(p * m, s + 1) for m, s in divisors]
    den = t.denominator ** len(primes)
    weighted = []
    values = []
    for j in range(len(primes) + 1):
        w = (1 if j == 0 else -t ** j * comb(j - 1, degree))
        exact = den * w
        assert exact == int(exact)
        values.append(int(exact))
        assert sum(comb(j, s) * coefficient(s, degree, t) for s in range(j + 1)) == w
    for m, s in divisors:
        g = coefficient(s, degree, t)
        assert abs(g) <= 1 and den * g == int(den * g)
        weighted.append((m, int(den * g) * (period // m)))
    loads = [sum(n % p == 0 for p in primes) for n in range(period)]
    scores = [values[j] for j in loads]
    full = sum(scores)
    assert full == sum(c for _, c in weighted)
    for h in heights:
        active = sum(scores[n % period] for n in range(1, h + 1))
        minimum = active
        maximum = None
        sum_squares = 0
        for b in range(period):
            sum_squares += active ** 2
            parts = [c * (((b + h) % m) - (b % m)) for m, c in weighted]
            assert sum(parts) == h * full - period * active
            large = sum(term for term, (m, _) in zip(parts, weighted) if m > cut)
            assert abs(sum(parts) - large) <= cut * den * period
            minimum = min(minimum, active)
            maximum = large if maximum is None else max(maximum, large)
            active += scores[(b + h + 1) % period] - scores[(b + 1) % period]
        assert abs(maximum - (h * full - period * minimum)) <= cut * den * period
        if degree == 1:
            variance = Fraction(sum_squares, period * den ** 2) - Fraction(h * full, period * den) ** 2
            assert variance == frequency_variance(primes, divisors, h, t)
        print(f"x={x}, H={h}, k={degree}, min T={Fraction(minimum, den)}")


if __name__ == "__main__":
    for order in (1, 3):
        for x in (7, 11, 13):
            verify(x, order, Fraction(1, 4), (x, 2 * x))
