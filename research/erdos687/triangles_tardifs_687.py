"""Build separated arithmetic triangles for consecutive terminal prime labels."""
from argparse import ArgumentParser
from math import gcd,prod
from pathlib import Path
from extensions_semences_687 import first_primes
from rejouer_certificats_687 import crt


def construct(labels):
    if not labels or len(labels)%3 or sorted(set(labels))!=labels:
        raise ValueError("use an increasing list of 3g prime labels")
    small = [p for p in first_primes(2*len(labels)) if p<=2*len(labels)]
    W = prod(small)
    triangles,halves = [],{}
    for i in range(0,len(labels),3):
        p,q,r = labels[i:i+3]
        scale = gcd(r-q,q-p)
        base = [0,6*((r-q)//scale)*p,6*((r-p)//scale)*q]
        assert (base[2]-base[1])%r==0
        assert all(len({n%ell for n in base})==2 for ell in (p,q,r))
        permitted = [next(t for t in range(ell) if all((t+b)%ell for b in base)) for ell in small]
        start = crt(small,permitted)
        earlier = [n for tri in triangles for n in tri]
        for _ in range(2):
            for h in range(labels[0]):
                tri = [start+h*W+b for b in base]
                if all((m-n)%ell for ell in labels for m in earlier for n in tri):
                    break
            else:
                raise ValueError("no separate translate found within the chosen range")
            triangles.append(tri)
            earlier.extend(tri)
            for ell,j in ((p,0),(q,0),(r,1)):
                halves.setdefault(ell,[]).append(tri[j]%ell)
    sites = [n for tri in triangles for n in tri]
    for p in labels:
        for n in sites:
            hits = {m for m in sites if (m-n)%p==0}
            assert len(hits)<=2 and any(hits<=set(tri) for tri in triangles)
    assert all(sum((n%p==r) for p in labels for r in halves[p])==2 for n in sites)
    for ell in small:
        assert all(n%ell for n in sites)
    integral = {}
    for i in range(0,len(labels),3):
        p,q,r = labels[i:i+3]
        integral.update({p:halves[p][0],q:halves[q][0],r:halves[r][1]})
    assert sum(any(n%p==r for p,r in integral.items()) for n in sites)==5*len(labels)//3
    return triangles,halves,integral


def certificate(labels,triangles,halves,integral):
    def fs(values):
        return "{"+",".join(str(x) for x in values)+"}"
    def fun(name,values):
        return [f"def {name} : ℕ → ℕ"]+[f"  | {p} => {r}" for p,r in values.items()]+["  | _ => 0"]
    name = "Triangles"+str(labels[0])+"_"+str(labels[-1])
    sites = [n for tri in triangles for n in tri]
    text = ["import ComposantesTardives687","import StockTriangles687","import Mathlib.NumberTheory.PrimeCounting",f"namespace {name}","open Finset ComposantesTardives687",
            "set_option maxRecDepth 8192","set_option maxHeartbeats 32000000",
            f"def sites : Finset ℕ := {fs(sites)}",f"def primes : Finset ℕ := {fs(labels)}",
            f"def I := Finset.range {len(triangles)}","def part : ℕ → Finset ℕ"]
    text += [f"  | {i} => {fs(tri)}" for i,tri in enumerate(triangles)]+["  | _ => ∅"]
    text += fun("a", {p:r[0] for p,r in halves.items()})+fun("b",{p:r[1] for p,r in halves.items()})
    text += fun("integral",integral)
    text += ["theorem fractional : ∀ n∈sites, (∑ p∈primes,",
             "    ((if n%p=a p then 1 else 0)+(if n%p=b p then 1 else 0)))=(2:ℕ) := by decide +kernel",
             f"theorem integer_bound (f : ℕ → ℕ) : (primes.biUnion fun p => row sites p (f p)).card≤{5*len(labels)//3} := by",
             "  have h := by_atlas I primes sites part (by decide +kernel) (by decide +kernel) (by decide +kernel) f",
             f"  exact h.trans (by decide +kernel : I.card+primes.card≤{5*len(labels)//3})",
             f"theorem attained : (primes.biUnion fun p => row sites p (integral p)).card={5*len(labels)//3} := by decide +kernel",
             f"theorem consecutive : ({labels[-1]}:ℕ).primesLE \\ ({labels[0]-1}:ℕ).primesLE=primes := by",
             f"  have interval : ({labels[-1]}:ℕ).primesLE \\ ({labels[0]-1}:ℕ).primesLE = (Icc {labels[0]} {labels[-1]}).filter Nat.Prime := by",
             "    ext n", "    simp only [mem_sdiff,Nat.mem_primesLE,mem_filter,mem_Icc]",
             "    constructor", "    · rintro ⟨⟨hi,pr⟩,outside⟩",
             f"      have lo : {labels[0]}≤n := by",
             "        by_contra! small", "        exact outside ⟨by omega,pr⟩",
             "      exact ⟨⟨lo,hi⟩,pr⟩", "    · rintro ⟨⟨lo,hi⟩,pr⟩",
             "      exact ⟨⟨hi,pr⟩,fun h => (by omega : False)⟩",
             "  rw [interval]", "  decide +kernel",
             "theorem admissible : ∀ p : ℕ, p.Prime → ∃ r<p, ∀ n∈sites, n%p≠r := by",
             f"  apply StockTriangles687.admissible (K:={len(sites)}) (by decide +kernel)",
             "  exact of_decide_eq_true (by decide +kernel)",
             f"end {name}",f"#print axioms {name}.fractional",f"#print axioms {name}.integer_bound",
             f"#print axioms {name}.attained",f"#print axioms {name}.consecutive",f"#print axioms {name}.admissible",""]
    return name,"\n".join(text)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--start",type=int,default=1549)
    parser.add_argument("--groups",type=int,default=2)
    parser.add_argument("--lean",action="store_true")
    args=parser.parse_args()
    labels=[p for p in first_primes(args.start+3*args.groups) if p>=args.start][:3*args.groups]
    triangles,halves,integral=construct(labels)
    print("terminal primes",labels,"triangles",triangles,"fractional",6*args.groups,
          "integral",5*args.groups,flush=True)
    if args.lean:
        name,text=certificate(labels,triangles,halves,integral)
        Path(name+".lean").write_text(text,encoding="utf8")
