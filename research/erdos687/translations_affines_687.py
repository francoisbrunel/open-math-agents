"""Verify restrictions blocking affine images of the certified 5261 cover."""
import json
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path


def check(profile, height, moduli, degree):
    q = moduli[0]
    banned = {p: set() for p in moduli}
    rows = []
    for d in range(-degree, degree + 1):
        if d == 0:
            continue
        inverses = [pow(d, -1, p) for p in moduli]
        for t in range(-height, height + 1):
            residues = tuple((profile[p] - t) * inv % p
                             for p, inv in zip(moduli, inverses))
            i = len(moduli) * residues[0] // q
            banned[moduli[i]].add(residues[i])
            rows.append(residues)
    assert all(any(v in banned[p] for p, v in zip(moduli, row)) for row in rows)
    volume = prod(Fraction(p - len(banned[p]), p) for p in moduli)
    print(f"D={degree}, primes={moduli}, excluded={[len(banned[p]) for p in moduli]}, "
          f"checked={len(rows)}, volume={volume} ({float(volume):.6f})")


if __name__ == "__main__":
    source = Path(__file__).with_name("Couverture1223_5261.json")
    record = json.loads(source.read_text())["200"]
    primes = [p for p in range(2, record["x"] + 1)
              if all(p % j for j in range(2, isqrt(p) + 1))]
    profile = dict(zip(primes, record["residues"], strict=True))
    height = record["Y"]
    assert all(any(n % p == a for p, a in profile.items()) for n in range(1, height + 1))
    for degree, moduli in [(1, [829, 827]), (2, [1093, 1097]),
                           (3, [1163, 1181]), (4, [1031, 1019])]:
        check(profile, height, moduli, degree)
