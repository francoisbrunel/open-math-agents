"""Check the capacity of the terminal rows at either end of the 6315 witness."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from arbre_poids_687 import inspect, weight_gap
from elimination_terminale_687 import read_witness


def instance(anchor, primes, cutoff, first):
    old = [p for p in primes if p <= cutoff]
    sites = [n for n in range(first, first + 6316) if all((n-anchor) % p for p in old)]
    cells = {p: defaultdict(list) for p in primes if p > cutoff}
    for p, rows in cells.items():
        for n in sites:
            rows[n % p].append(n)
    return sites, cells


def lean_certificate(anchor, primes, records):
    """Emit the two strongest verified cuts and split expensive row checks into packets."""
    def table(pairs):
        return "[" + ",".join(f"({a},{b})" for a, b in pairs) + "]"

    lines = ["import ObstructionBords6315", "namespace BordsCertifies6315",
             "open ChargePonderee687 ObstructionBords6315",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 32000000"]
    for first in (0, 1):
        r = min((r for r in records if r["first"] == first), key=lambda r:r["cutoff"])
        z = r["cutoff"]
        _, cells = instance(anchor, primes, z, first)
        weights = dict(r["weights"])
        caps = [(p,max(sum(weights.get(n,0) for n in group) for group in rows.values()))
                for p, rows in cells.items()]
        name = "Left" if first == 0 else "Right"
        lines.extend([f"namespace {name}",
                      "private def S : Table := " + table(sorted(weights.items())),
                      "private def E : Table := " + table((p,anchor%p) for p in primes if p<=z)])
        packets, checks = [], []
        for i in range(0,len(caps),4):
            packets.append(f"C{i}")
            checks.append(f"h{i}")
            lines.extend([f"private def C{i} : Table := "+table(caps[i:i+4]),
                          f"private theorem h{i} : C{i}.all (within S) = true := by decide +kernel"])
        lines.extend(["private def Q : Table := " + " ++ ".join(packets),
                      f"theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ {z}, p.Prime → a p%p=anchor%p) :",
                      f"    ¬∀ n ∈ Finset.Icc {first} {first+6315}, ∃ p ∈ (1583:ℕ).primesLE, n%p=a p%p := by",
                      f"  apply reject {first} {first+6315} {z} S E Q _ _ _ _ a fixed",
                      "  · decide +kernel","  · decide +kernel",
                      "  · simp only [Q,List.all_append," + ",".join(checks) + ",Bool.and_self]",
                      "  · decide +kernel",f"end {name}"])
    lines.extend(["end BordsCertifies6315","#print axioms BordsCertifies6315.Left.obstruction",
                  "#print axioms BordsCertifies6315.Right.obstruction"])
    return "\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="*")
    parser.add_argument("--weights", action="store_true")
    parser.add_argument("--save", type=Path, help="write the strictly separating weights found")
    parser.add_argument("--verify", type=Path, help="check saved integer weights without the LP solver")
    parser.add_argument("--lean", type=Path, help="emit Lean statements from verified weights")
    args = parser.parse_args()
    anchor, primes = read_witness(Path("Plein1583_6315.lean"))
    if args.verify:
        saved = json.loads(args.verify.read_text())
        for record in saved:
            cutoff, first = record["cutoff"], record["first"]
            sites, cells = instance(anchor, primes, cutoff, first)
            weights = dict(record["weights"])
            if not (set(weights) <= set(sites) and all(type(v) is int and v > 0 for v in weights.values())):
                raise ValueError("Invalid support or weights")
            choices = {p: set(rows) for p, rows in cells.items()}
            gap = weight_gap(weights, cells, choices)
            if gap <= 0:
                raise ValueError("No separation")
            print(f"Verified z={cutoff}, first={first}, integer separation={gap}")
        if args.lean:
            args.lean.write_text(lean_certificate(anchor,primes,saved),encoding="utf-8")
    records = []
    for cutoff in args.cutoffs:
        for first in (0, 1):
            sites, cells = instance(anchor, primes, cutoff, first)
            choices = {p: set(rows) for p, rows in cells.items()}
            bound = sum(max(map(len, rows.values())) for rows in cells.values())
            print(f"z={cutoff}, first={first}, survivors={len(sites)}, capacity={bound}", end="")
            if args.weights:
                weights = dict(inspect(sites, cells, choices).get("weights", []))
                gap = weight_gap(weights, cells, choices)
                print(f", integer separation={gap}", end="")
                if weights:
                    assert gap > 0
                    records.append(dict(cutoff=cutoff, first=first, weights=sorted(weights.items())))
            print(flush=True)
    if args.save:
        if not records:
            parser.error("--save needs a positive separation from --weights")
        args.save.write_text(json.dumps(records, separators=(",",":")) + "\n")


if __name__ == "__main__":
    main()
