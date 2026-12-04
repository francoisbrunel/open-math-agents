"""Replay the strongest two pinned-prefix trees and emit standalone Lean proofs."""
import json
from pathlib import Path

from arbre_poids_687 import certify, open_leaves, split
from elimination_terminale_687 import read_witness
from inspecter_bords_6315 import instance


def table(pairs):
    return "[" + ",".join(f"({a},{b})" for a, b in pairs) + "]"


def emit(first, cutoff, module):
    anchor, primes = read_witness(Path("Plein1583_6315.lean"))
    sites, cells = instance(anchor, primes, cutoff, first)
    choices = {p: set(rows) for p, rows in cells.items()}
    tree = json.loads(Path(f"Bifurcations6315_{cutoff}_{first}.json").read_text())
    leaves, covers = certify(tree, cells, choices, set(sites))
    if not leaves or covers or open_leaves(tree):
        raise ValueError("Incomplete obstruction")
    bounds = f"{first} {first + 6315} {cutoff}"
    lines = ["import BranchesBords6315", f"namespace {module}",
             "open ChargePonderee687 ObstructionBords6315 BranchesBords6315",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 32000000",
             "private def E : Table := " + table((p, anchor % p) for p in primes if p <= cutoff),
             "private def D1 : Domain := fun _ _ => true"]

    def visit(node, domain, i):
        target = f"private theorem h{i} : Impossible {bounds} D{i} :="
        if "children" in node:
            p, (r,) = node["prime"], node["residues"]
            parts = split(domain, p, [r])
            for side, (child, part) in enumerate(zip(node["children"], parts, strict=True)):
                j = 2*i + side
                truth = "true" if side == 0 else "false"
                lines.append(f"private def D{j} : Domain := restrict D{i} {p} {r} {truth}")
                visit(child, part, j)
            lines.append(f"{target} branch D{i} {p} {r} h{2*i} h{2*i+1}")
            return
        weights = dict(node["weights"])
        caps = [(p, max(sum(weights.get(n, 0) for n in cells[p][r]) for r in rows))
                for p, rows in domain.items()]
        lines.append(f"private def S{i} : Table := " + table(sorted(weights.items())))
        packets, checks = [], []
        for start in range(0, len(caps), 4):
            name, check = f"C{i}_{start}", f"v{i}_{start}"
            packets.append(name)
            checks.append(check)
            lines.extend([f"private def {name} : Table := " + table(caps[start:start+4]),
                          f"private theorem {check} : {name}.all (fits D{i} S{i}) = true := by decide +kernel"])
        lines.extend([f"private def Q{i} : Table := " + " ++ ".join(packets),
                      target + " by", f"  apply leaf {bounds} D{i} S{i} E Q{i}",
                      "  · decide +kernel", "  · decide +kernel",
                      f"  · simp only [Q{i},List.all_append," + ",".join(checks) + ",Bool.and_self]",
                      "  · decide +kernel"])

    visit(tree, choices, 1)
    lines.extend([f"theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ {cutoff}, p.Prime → a p%p=anchor%p) :",
                  f"    ¬∀ n ∈ Finset.Icc {first} {first+6315}, ∃ p ∈ (1583:ℕ).primesLE, n%p=a p%p :=",
                  "  h1 a fixed (fun _ => rfl)", f"end {module}", f"#print axioms {module}.obstruction"])
    Path(module + ".lean").write_text("\n".join(lines)+"\n", encoding="utf-8")
    print(f"{module}: {leaves} exact integer leaves")


if __name__ == "__main__":
    emit(0, 1049, "BrancheGauche6315")
    emit(1, 1051, "BrancheDroite6315")
