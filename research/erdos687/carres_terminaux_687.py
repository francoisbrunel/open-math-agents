"""Construct and certify the three-quarter example for consecutive terminal pairs."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
from extensions_semences_687 import first_primes
from rejouer_certificats_687 import crt


def make(labels):
    count = len(labels)
    if not count or count%2:
        raise ValueError("an even positive number of labels is required")
    small = [p for p in first_primes(2*count) if p<=2*count]
    step = prod(small)
    sites, masks = [], {}
    for p,q in zip(labels[::2],labels[1::2]):
        shape = [0,6*p,6*q,6*(p+q)]
        offsets = [next(r for r in range(t) if all((r+n)%t for n in shape)) for t in small]
        start = crt(small,offsets)
        for j in range(labels[0]):
            square = [start+j*step+n for n in shape]
            if all((n-m)%t for t in labels for n in square for m in sites):
                break
        else:
            raise ValueError("no separate square translation found")
        sites.extend(square)
        masks[p] = (square[0]%p,square[2]%p)
        masks[q] = (square[0]%q,square[1]%q)
    for p,q in zip(labels[::2],labels[1::2]):
        assert all(sum(n%p==m%p or n%q==t%q for n in sites)<=3 for m in sites for t in sites)
    assert all(sum(n%p in masks[p] for p in labels)==2 for n in sites)
    return sites,masks


def lean(labels,sites,masks):
    def fs(v):
        return "{"+",".join(map(str,v))+"}"
    name = f"Carres{labels[0]}_{labels[-1]}"
    pairs = list(zip(labels[::2],labels[1::2]))
    s = ["import BudgetPaires687","import StockTriangles687",f"namespace {name}",
         "open Finset ComposantesTardives687","set_option maxRecDepth 8192","set_option maxHeartbeats 32000000",
         "def sites : Finset ℕ := "+fs(sites),"def labels : Finset ℕ := "+fs(labels),
         "def pairs : Finset (ℕ×ℕ) := "+fs([f"({p},{q})" for p,q in pairs])]
    for j,fun in enumerate(["a","b"]):
        s += [f"def {fun} : ℕ → ℕ"]+[f"  | {p} => {masks[p][j]}" for p in labels]+["  | _ => 0"]
    k = len(pairs)
    s += ["theorem fractional : ∀ n∈sites, (∑ p∈labels, ((if n%p=a p then 1 else 0)+",
          "    (if n%p=b p then 1 else 0)))=(2:ℕ) := by decide +kernel",
          "theorem integer_bound (f : ℕ → ℕ) :",
          f"    (labels.biUnion fun p => row sites p (f p)).card≤{3*k} := by",
          "  have covered : labels ⊆ pairs.biUnion (fun d => {d.1,d.2}) := by decide +kernel",
          "  have sub : labels.biUnion (fun p => row sites p (f p)) ⊆",
          "      pairs.biUnion (fun d => row sites d.1 (f d.1) ∪ row sites d.2 (f d.2)) := by",
          "    intro n hn","    obtain ⟨p,hp,hit⟩ := mem_biUnion.mp hn",
          "    obtain ⟨d,hd,choice⟩ := mem_biUnion.mp (covered hp)","    apply mem_biUnion.mpr",
          "    refine ⟨d,hd,?_⟩","    rcases (show p=d.1 ∨ p=d.2 by simpa using choice) with rfl|rfl",
          "    · exact mem_union_left _ hit","    · exact mem_union_right _ hit",
          "  have h := BudgetPaires687.total pairs sites (by decide +kernel) (fun _ => 3) (by decide +kernel) f",
          f"  exact ((card_le_card sub).trans h).trans (by decide +kernel : (∑ _d∈pairs,3)≤{3*k})",
          f"theorem attained : (labels.biUnion fun p => row sites p (a p)).card={3*k} := by decide +kernel",
          "theorem admissible : ∀ p : ℕ, p.Prime → ∃ r<p, ∀ n∈sites, n%p≠r := by",
          f"  apply StockTriangles687.admissible (K:={4*k}) (by decide +kernel)",
          "  exact of_decide_eq_true (by decide +kernel)",
          f"theorem consecutive : (Icc {labels[0]} {labels[-1]}).filter Nat.Prime=labels := by decide +kernel",
          f"end {name}"]+[f"#print axioms {name}.{th}" for th in ["fractional","integer_bound","attained","admissible","consecutive"]]
    return name,"\n".join(s)+"\n"


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--start",type=int,default=1549)
    cli.add_argument("--pairs",type=int,default=2)
    cli.add_argument("--lean",action="store_true")
    args=cli.parse_args()
    labels=[p for p in first_primes(args.start+2*args.pairs) if p>=args.start][:2*args.pairs]
    sites,masks=make(labels)
    print(labels,sites,"fractional",len(sites),"integral",3*args.pairs)
    if args.lean:
        name,data=lean(labels,sites,masks)
        Path(name+".lean").write_text(data,encoding="utf8")
