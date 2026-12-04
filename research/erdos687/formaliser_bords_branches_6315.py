"""Replay the pinned-prefix trees at both endpoints and emit their Lean proofs."""
import json
from pathlib import Path

from arbre_poids_687 import certify, open_leaves, split
from elimination_terminale_687 import read_witness
from inspecter_bords_6315 import instance


def table(pairs):
    return "[" + ",".join(f"({a},{b})" for a, b in pairs) + "]"


def emit(first, cutoff, module, binary=False):
    anchor, primes = read_witness(Path("Plein1583_6315.lean"))
    sites, cells = instance(anchor, primes, cutoff, first)
    choices = {p: set(rows) for p, rows in cells.items()}
    tree = json.loads(Path(f"Bifurcations6315_{cutoff}_{first}.json").read_text())
    leaves, covers = certify(tree, cells, choices, set(sites))
    if not leaves or covers or open_leaves(tree):
        raise ValueError("Incomplete obstruction")
    bounds = f"{first} {first + 6315} {cutoff}"
    origin = "BordsBinaires1039.anchor" if binary else "BordsBranchesCertifies6315.anchor"
    checker = "BordsPoidsBinaires6315.fits" if binary else "fits"
    lines = [f"namespace {module}",
             "open ChargePonderee687 BranchesBords6315",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 32000000",
             "private def E : Table := " + table((p, anchor % p) for p in primes if p <= cutoff),
             "private def D1 : Domain := fun _ _ => true"]
    if binary:
        lines.extend(["private def sites : List ℕ := "+str(sites),
                      "private def names : List ℕ := "+str(list(cells)),
                      "private def enumerated : List ℕ := "+str(primes),
                      "private def composite (n : ℕ) := ([2,3,5,7,11,13,17,19,23,29,31,37] : List ℕ).any",
                      "    (fun d => decide (1<d ∧ d<n ∧ n%d=0))",
                      "private theorem checked : (List.range 1584).all (fun n => decide (n<2) || composite n || decide (n∈enumerated)) = true := by decide +kernel",
                      "private theorem listed {p : ℕ} (h : p∈labels) : p∈enumerated := by",
                      "  obtain ⟨inside,pr⟩ := List.mem_filter.mp h",
                      "  have prime : p.Prime := of_decide_eq_true pr",
                      "  have big := prime.two_le",
                      "  have no : composite p = false := by",
                      "    cases e : composite p with",
                      "    | false => rfl",
                      "    | true =>",
                      "      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp e",
                      "      obtain ⟨one,lt,dvd⟩ := of_decide_eq_true hd",
                      "      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero dvd) with a|a <;> omega",
                      "  have ok := List.all_eq_true.mp checked p inside",
                      "  simpa [no,show ¬p<2 by omega] using ok",
                      "private theorem splitEnum : enumerated.all (fun p =>",
                      f"    if p≤{cutoff} then decide ((p,{origin}%p)∈E) else decide (p∈names)) = true := by decide +kernel",
                      "private theorem splitLabels : labels.all (fun p =>",
                      f"    if p≤{cutoff} then decide ((p,{origin}%p)∈E) else decide (p∈names)) = true :=",
                      "  List.all_eq_true.mpr (fun p hp => List.all_eq_true.mp splitEnum p (listed hp))",
                      f"private theorem points : sites.all (BordsPoidsBinaires6315.cleared {first} {first+6315} E) = true := by decide +kernel"])

    def visit(node, domain, i):
        target = f"private theorem h{i} : Impossible {bounds} {origin} D{i} :="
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
        size = 8 if binary else 4
        for start in range(0, len(caps), size):
            name, check = f"C{i}_{start}", f"v{i}_{start}"
            packets.append(name)
            checks.append(check)
            lines.extend([f"private def {name} : Table := " + table(caps[start:start+size]),
                          f"private theorem {check} : {name}.all ({checker} D{i} S{i}) = true := by decide +kernel"])
        if binary:
            apply = (f"  exact BordsPoidsBinaires6315.leaf {bounds} {origin} D{i} S{i} E Q{i} "
                     "sites names splitLabels (by decide +kernel) points")
        else:
            apply = f"  apply leaf {bounds} {origin} D{i} S{i} E Q{i}"
        simp = f"simp only [Q{i},List.all_append," + ",".join(checks) + ",Bool.and_self]"
        lines.extend([f"private def Q{i} : Table := " + " ++ ".join(packets),
                      target + " by", apply])
        if binary:
            lines.extend(["    (by decide +kernel)", "    (by "+simp+")", "    (by decide +kernel)"])
        else:
            lines.extend(["  · decide +kernel", "  · decide +kernel",
                          "  · "+simp, "  · decide +kernel"])

    if binary and first == 1 and cutoff == 1039:
        tight = json.loads(Path("Egalite6315_1039_1.json").read_text())
        w = dict(tight["weights"])
        if set(w)-set(sites) or len(w) != 76 or set(w.values()) != {1}:
            raise ValueError("Invalid unit stock")
        doubles = [(p,r) for p, rows in cells.items() for r, group in rows.items()
                   if sum(w.get(n,0) for n in group)>1]
        if doubles != [(1291,855)]:
            raise ValueError("Unexpected double rows")
        unused, excluded = split(choices,1291,[855])
        certify(tight,cells,excluded,set(sites))
        lines.append("private def D0 : Domain := restrict D1 1291 855 false")
        visit(tight,excluded,0)
        lines.extend([f"theorem forced (a : ℕ → ℕ) (fixed : ∀ p ≤ 1039, p.Prime → a p%p={origin}%p)",
                      "    (cover : ∀ n, 1≤n → n≤6316 → ∃ p≤1583, p.Prime ∧ n%p=a p%p) :",
                      "    a 1291%1291=855 := by",
                      "  by_contra miss", "  apply h0 a fixed _ cover", "  intro p",
                      "  by_cases eq : p=1291 <;> simp [D0,D1,restrict,eq,miss]",
                      f"#print axioms {module}.forced"])
    visit(tree, choices, 1)
    lines.extend([f"theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ {cutoff}, p.Prime → a p%p={origin}%p) :",
                  f"    ¬∀ n, {first}≤n → n≤{first+6315} → ∃ p≤1583, p.Prime ∧ n%p=a p%p :=",
                  "  h1 a fixed (fun _ => rfl)", f"end {module}", f"#print axioms {module}.obstruction"])
    print(f"{module}: {leaves} exact integer leaves")
    return "\n".join(lines)


if __name__ == "__main__":
    anchor, _ = read_witness(Path("Plein1583_6315.lean"))
    Path("AncreBinaire1039.lean").write_text(
        f"import BordsPoidsBinaires6315\n\ndef BordsBinaires1039.anchor : ℕ := {hex(anchor)}\n",
        encoding="utf-8")
    for first, name in [(0, "BrancheGauche1039"), (1, "BrancheDroite1039")]:
        proof = emit(first, 1039, name, binary=True)
        Path(name+".lean").write_text("import AncreBinaire1039\n\n"+proof+"\n", encoding="utf-8")
    corollaries = ["import BrancheGauche1039", "import BrancheDroite1039",
                   "abbrev BordsBranchesCertifies6315.anchor := BordsBinaires1039.anchor"]
    for first, cutoff, side in [(0, 1049, "Gauche"), (1, 1051, "Droite")]:
        name = f"Branche{side}6315"
        emit(first, cutoff, name)
        corollaries += [f"namespace {name}",
                        f"theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ {cutoff}, p.Prime → a p%p=BordsBinaires1039.anchor%p) :",
                        f"    ¬∀ n, {first}≤n → n≤{first+6315} → ∃ p≤1583, p.Prime ∧ n%p=a p%p :=",
                        f"  Branche{side}1039.obstruction a (fun p hp prime => fixed p (by omega) prime)",
                        f"end {name}", f"#print axioms {name}.obstruction"]
    Path("BordsBranchesCertifies6315.lean").write_text("\n".join(corollaries)+"\n", encoding="utf-8")
