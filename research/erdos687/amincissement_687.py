"""Recover the uncovered count from rational thinning samples on a fixed band."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, prod
from pathlib import Path

from extensions_semences_687 import first_primes


def weights(nodes):
    assert len(set(nodes)) == len(nodes) and all(0 < t < 1 for t in nodes)
    return [(1-t*t)*prod(s*(1-s*t)/(s-t) for s in nodes if s != t) for t in nodes]


def residual(nodes, length):
    data = [Q(j == 0) for j in range(length)]
    for t in nodes:
        state = Q(0)
        transformed = []
        for x in data:
            transformed.append(-t*((1-t*t)*state-t*x))
            state = x+t*state
        data = transformed
    return data


def check_filter(nodes, length):
    coeff = weights(nodes)
    values = residual(nodes, length)
    for j, value in enumerate(values):
        assert value == (j == 0) - sum(w*t**j for w, t in zip(coeff, nodes))
    assert sum(v*v for v in values) <= prod(nodes)**2
    return coeff


def histogram(height, primes, residues):
    assert len(primes) == len(residues)
    loads = [0]*height
    for p, r in zip(primes, residues):
        for i in range((r-1) % p, height, p):
            loads[i] += 1
    return Counter(loads)


def sample(hist, t):
    return sum(count*t**z for z, count in hist.items())


if __name__ == "__main__":
    small = [2, 3, 5]
    for residues in product(*(range(p) for p in small)):
        counts = histogram(prod(small), small, residues)
        for t in (Q(1, 4), Q(2, 5), Q(3, 4)):
            assert sample(counts, t) == prod(p-1+t for p in small)
    primes = first_primes(200)
    record = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    height = 5261
    hist = histogram(height, primes, record["residues"])
    assert hist[0] == 0
    nodes = [Q(1,4), Q(1,3), Q(5,12), Q(1,2)]
    coeff = check_filter(nodes, len(primes)+1)
    empirical = [sample(hist, t)/height for t in nodes]
    model = [prod((p-1+t)/p for p in primes) for t in nodes]
    delta = sum(w*(u-v) for w,u,v in zip(coeff,empirical,model))
    density = prod(Q(p-1,p) for p in primes)
    assert abs(delta+density) <= 2*prod(nodes)
    assert delta + 2*prod(nodes) < 0
    signal = Q(23, 500)
    assert model[0] - empirical[0] > signal
    tail = sum(Q(comb(200, j)*3**(200-j), 4**200)
               for j in range(201) if not 35 <= j <= 65)
    assert tail < signal/4
    print("Four deletion rates:", ", ".join(str(t) for t in nodes))
    print("Full-period zero-hit density:", format(float(density), ".8f"))
    print("Filtered interval minus full-period density:", format(float(delta), ".8f"))
    print("Certified error at most", 2*prod(nodes))
    print("Single-rate deviations:", [round(float(u-v), 7) for u,v in zip(empirical,model)])
    print("At rate 1/4, probability of removing outside 35..65 rows:", round(float(tail), 8))
