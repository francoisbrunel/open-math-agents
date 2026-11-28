"""Search for a prefix completion by packing disjoint pieces of prime rows."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def solve(primes, residues, early, lo, hi, seconds):
    import highspy

    points = uncovered(lo, hi, primes[:early], residues[:early])
    late = primes[early:]
    target = len(points)-len(late)
    solver = highspy.Highs()
    solver.setOptionValue("output_flag", False)
    solver.setOptionValue("threads", 1)
    solver.setOptionValue("time_limit", seconds)
    solver.setOptionValue("mip_rel_gap", 0)
    solver.setOptionValue("objective_target", target-0.5)
    solver.setMaximize()
    by_point = defaultdict(list)
    packets = []
    for p in late:
        groups = defaultdict(list)
        for n in points:
            groups[n % p].append(n)
        color = []
        for row in groups.values():
            for length in range(2, len(row)+1):
                for packet in combinations(row, length):
                    variable = solver.addBinary(obj=length-1)
                    packets.append((p, packet))
                    color.append(variable)
                    for n in packet:
                        by_point[n].append(variable)
        if color:
            solver.addConstr(solver.qsum(color) <= 1)
    for choices in by_point.values():
        solver.addConstr(solver.qsum(choices) <= 1)
    assigned = defaultdict(list)
    for n in points:
        for p, r in zip(late, residues[early:]):
            if n % p == r:
                assigned[p].append(n)
                break
    warm = highspy.HighsSolution()
    initial = {(p,tuple(row)) for p,row in assigned.items() if len(row) >= 2}
    warm.col_value = [float(packet in initial) for packet in packets]
    solver.setSolution(warm)
    solver.run()
    solution = solver.getSolution()
    selected = [packet for packet, value in zip(packets, solution.col_value) if value > 0.5]
    used = {p: packet[0] % p for p, packet in selected}
    saved = sum(len(row)-1 for _, row in selected)
    print(f"[{lo},{hi-1}] prefix {early}: {len(packets)} packets, "
          f"savings {saved}/{target}, status {solver.modelStatusToString(solver.getModelStatus())}",
          flush=True)
    if saved < target:
        return None
    missed = [n for n in points if all(n % p != r for p, r in used.items())]
    available = [p for p in late if p not in used]
    assert len(missed) <= len(available)
    used.update((p, n % p) for p, n in zip(available, missed))
    result = [used.get(p, r) for p, r in zip(primes, residues)]
    assert not uncovered(lo, hi, primes, result)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--seconds", type=float, default=90)
    cli.add_argument("--early", type=int, default=113)
    cli.add_argument("--start", type=int, default=1)
    cli.add_argument("--height", type=int, default=5262)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    primes = first_primes(200)
    seed = json.loads(Path("Couverture1223_5261.json").read_text())["200"]["residues"]
    hi = args.start+args.height
    rows = solve(primes, seed, args.early, args.start, hi, args.seconds)
    if rows is not None:
        left, right = args.start-1, hi
        while any(left % p == r for p, r in zip(primes, rows)):
            left -= 1
        while any(right % p == r for p, r in zip(primes, rows)):
            right += 1
        rows = [(r-left) % p for p, r in zip(primes, rows)]
        height = right-left-1
        assert not uncovered(1, height+1, primes, rows)
        with args.output.open("x", encoding="ascii") as out:
            json.dump({"200": {"x": 1223, "Y": height, "residues": rows}}, out)
        print(f"Verified coverage through {height}.")
