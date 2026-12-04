"""Replay the exact three-part matching reduction at the right endpoint."""
import json
from pathlib import Path

from elimination_terminale_687 import read_witness
from inspecter_bords_6315 import instance


def build():
    a, ps = read_witness(Path("Plein1583_6315.lean"))
    sites, cells = instance(a, ps, 1039, 1)
    weights = dict(json.loads(Path("Egalite6315_1039_1.json").read_text())["weights"])
    tight = set(weights)
    assert tight <= set(sites) and set(weights.values()) == {1}
    doubles = [(p,r) for p, rows in cells.items() for r, group in rows.items()
               if len(tight.intersection(group)) >= 2]
    assert doubles == [(1291,855)] and set(cells[1291][855]) == {2146,4728}
    labels = sorted(set(cells)-{1291})
    reps = sorted(tight-{2146,4728})
    outside = sorted(set(sites)-tight)
    assert len(labels) == len(reps) == 74 and len(outside) == 71
    places = set(outside)
    edges = {n: [] for n in outside}
    for i, p in enumerate(labels):
        for j, t in enumerate(reps):
            eligible = places.intersection(cells[p][t%p])
            assert len(eligible) <= 1
            for n in eligible:
                edges[n].append((i,j))
    return labels, reps, edges


if __name__ == "__main__":
    labels,reps,edges = build()
    print(f"{len(labels)} primes, {len(reps)} representatives, {len(edges)} demands, "
          f"{sum(map(len,edges.values()))} triples")
