"""Generate the Lean proof for the archived, fully closed 130-row tree."""

import argparse
import json
from pathlib import Path

from arbre_poids_687 import certify, instance, open_leaves, split


def table(items):
    entries = [f"({a},{b})" for a,b in items]
    return "[" + ",\n   ".join(",".join(entries[i:i+8])
                              for i in range(0, len(entries), 8)) + "]"


def generate(document):
    assert document["early"] == 130 and open_leaves(document["root"]) == 0
    sites, cells = instance(130)
    domain = {q:frozenset(rows) for q,rows in cells.items()}
    leaves, covers = certify(document["root"], cells, domain, set(sites))
    assert leaves and not covers
    out = ["import ArbreExtension687", "namespace ObstacleExtension130",
           "open ChargePonderee687 ArbreExtension687",
           "set_option maxRecDepth 65536", "set_option maxHeartbeats 16000000",
           "private def d0 : Domain := fun _ _ => true"]

    def emit(node, choices, name):
        if "weights" not in node:
            p = node["prime"]
            r, = node["residues"]
            for bit, side, child, part in zip(("true", "false"), ("a","b"),
                    node["children"], split(choices, p, [r])):
                child_name = name+side
                out.append(f"private def d{child_name} := restrict d{name} {p} {r} {bit}")
                emit(child, part, child_name)
            out.append(f"private theorem t{name} : impossible d{name} := "
                       f"branch d{name} {p} {r} t{name}a t{name}b")
            return
        weights = dict(node["weights"])
        capacities = [(q,max(sum(weights.get(n,0) for n in cells[q][r]) for r in residues))
                      for q,residues in choices.items()]
        out.append(f"private def w{name} : Table := {table(weights.items())}")
        chunks = []
        checks = []
        for i in range(0,len(capacities),5):
            label = f"c{name}_{i}"
            out.append(f"private def {label} : Table := {table(capacities[i:i+5])}")
            out.append(f"private theorem ok{label} : {label}.all (fits d{name} w{name}) "
                       f"= true := by decide +kernel")
            chunks.append(label)
            checks.append("ok"+label)
        out.append(f"private def p{name} := " + " ++ ".join(chunks))
        out.append(f"private theorem t{name} : impossible d{name} := by\n"
                   f"  apply leaf d{name} w{name} p{name}\n"
                   f"  · simp only [p{name},List.all_append,{','.join(checks)},Bool.and_self]\n"
                   f"  all_goals decide +kernel")

    emit(document["root"], domain, "0")
    out.extend(["theorem obstruction (a : ℕ → ℕ) (h : fixed a) : ¬ covers a :=",
                "  t0 a h (fun _ => rfl)", "end ObstacleExtension130",
                "#print axioms ObstacleExtension130.obstruction"])
    return "\n\n".join(out)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    doc = json.loads(Path("ArbreExtension130_5262.json").read_text())
    with args.output.open("x",encoding="utf8") as dest:
        dest.write(generate(doc))
