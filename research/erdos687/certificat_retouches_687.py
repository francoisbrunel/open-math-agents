"""Encode private-site certificates for a two-edit obstruction in Lean."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
from elimination_terminale_687 import read_witness


def build(source, target):
    a, primes = read_witness(source)
    private = {p:[] for p in primes}
    for n in range(1,target):
        owners = [p for p in primes if (n-a)%p==0]
        if len(owners)==1 and len(private[owners[0]])<2:
            private[owners[0]].append(n)
    if any(not v for v in private.values()):
        raise ValueError("every old prime must have a private position")
    rows = [(p,a%p,private[p][0],private[p][-1]) for p in primes]
    if any((target-a)%p==0 for p in primes):
        raise ValueError("target is already covered")
    for p,_,u,v in rows:
        for q,_,s,t in rows:
            if p!=q and s%p==target%p and t%p==target%p and u%q==v%q:
                raise ValueError("the two selected private sites do not exclude a swap")
    cutoff = primes[-1]
    pieces = [rows[j:j+8] for j in range(0,len(rows),8)]
    bits = target.bit_length()
    factor_bits = isqrt(cutoff).bit_length()
    factors = sum(next((p for p in primes if p<n and n%p==0),0)<<(factor_bits*n)
                  for n in range(2,cutoff+1))
    name = f"Retouches{cutoff}_{target}"
    s = ["import DeuxRetouches687","import Mathlib.NumberTheory.PrimeCounting",f"namespace {name}",
         "open Finset","set_option maxRecDepth 65536","set_option maxHeartbeats 32000000",
         "structure Row where","  p : ℕ","  r : ℕ","  u : ℕ","  v : ℕ",
         f"def old : ℕ := {hex(a)}",f"def target : ℕ := {target}",
         f"def factor (n : ℕ) : ℕ := ({hex(factors)} >>> ({factor_bits}*n))%{2**factor_bits}"]
    for idx,col in [(2,"u"),(3,"v")]:
        table = sum(row[idx]<<(bits*row[0]) for row in rows)
        s.append(f"def {col} (n : ℕ) : ℕ := ({hex(table)} >>> ({bits}*n))%{2**bits}")
    for j,block in enumerate(pieces):
        s.append(f"def b{j} : List Row := ["+",".join("⟨"+",".join(map(str,row))+"⟩" for row in block)+"]")
    pool = " ++ ".join(f"b{j}" for j in range(len(pieces)))
    s += ["def pool := "+pool,
          "def pair (a b : Row) := decide ((a.u%b.p=b.r ↔ b.p=a.p) ∧ (a.v%b.p=b.r ↔ b.p=a.p) ∧",
          "  (a.p≠b.p → ¬(b.u%a.p=target%a.p ∧ b.v%a.p=target%a.p ∧ a.u%b.p=a.v%b.p)))",
          "def checked (a : Row) := pool.all (pair a)"]
    for j in range(len(pieces)):
        s.append(f"private theorem chk{j} : b{j}.all checked=true := by decide +kernel")
    s += ["private theorem matrix : pool.all checked=true := by",
          "  change ("+pool+").all checked=true","  simp only [List.all_append,"+
          ",".join(f"chk{j}" for j in range(len(pieces)))+",Bool.and_self]"]
    s += ["private theorem dataOK : pool.all (fun a => decide (",
          "    a.r=old%a.p ∧ a.u=u a.p ∧ a.v=v a.p ∧ 1≤a.u ∧ a.u<target ∧",
          "    1≤a.v ∧ a.v<target ∧ target%a.p≠a.r))=true := by decide +kernel",
          f"private theorem listed : (List.range' 2 {cutoff-1}).all (fun n =>",
          "    decide (1<factor n ∧ factor n<n ∧ n%factor n=0) || pool.any (fun a => a.p==n))=true := by decide +kernel",
          f"theorem liftPrime {{p : ℕ}} (hp : p∈({cutoff}:ℕ).primesLE) : ∃ a∈pool,a.p=p := by",
          "  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp",
          "  have yes := List.all_eq_true.mp listed p (List.mem_range'_1.mpr ⟨pr.two_le,by omega⟩)",
          "  rcases Bool.or_eq_true_iff.mp yes with bad|ok",
          "  · obtain ⟨lo,hi,mod0⟩ := of_decide_eq_true bad",
          "    rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero mod0) with h|h <;> omega",
          "  · simpa using List.any_eq_true.mp ok",
          f"theorem lower (f : ℕ → ℕ) (full : ∀ n,1≤n → n≤target → ∃ p∈({cutoff}:ℕ).primesLE,n%p=f p%p) :",
          f"    3≤(({cutoff}:ℕ).primesLE.filter fun p => old%p≠f p%p).card := by",
          "  have data (a : Row) (h : a∈pool) := of_decide_eq_true (List.all_eq_true.mp dataOK a h)",
          "  have check (a b : Row) (ha : a∈pool) (hb : b∈pool) :",
          "      (u a.p%b.p=old%b.p ↔ b.p=a.p) ∧ (v a.p%b.p=old%b.p ↔ b.p=a.p) ∧",
          "      (a.p≠b.p → ¬(u b.p%a.p=target%a.p ∧ v b.p%a.p=target%a.p ∧ u a.p%b.p=v a.p%b.p)) := by",
          "    have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp matrix a ha) b hb)",
          "    obtain ⟨ra,ua,va,_⟩ := data a ha","    obtain ⟨rb,ub,vb,_⟩ := data b hb",
          "    simpa only [ra,ua,va,rb,ub,vb] using h",
          f"  apply DeuxRetouches687.at_least_three ({cutoff}:ℕ).primesLE (fun _ => old) f u v target",
          "  · intro p hp","    obtain ⟨a,ha,rfl⟩ := liftPrime hp","    obtain ⟨r,_,_,_,_,_,_,miss⟩ := data a ha","    simpa [r] using miss"]
    for field in [".1",".2.1",".2.2"]:
        s += ["  · intro p hp q hq","    obtain ⟨a,ha,rfl⟩ := liftPrime hp",
              "    obtain ⟨b,hb,rfl⟩ := liftPrime hq",f"    exact (check a b ha hb){field}"]
    s += ["  · exact full target (by decide) le_rfl"]
    for col in ["u","v"]:
        s += ["  · intro p hp","    obtain ⟨a,ha,rfl⟩ := liftPrime hp",
              "    obtain ⟨_,ua,va,ul,uh,vl,vh,_⟩ := data a ha",
              f"    exact full ({col} a.p) (by omega) (by omega)"]
    s += [f"end {name}",f"#print axioms {name}.lower",""]
    return name,"\n".join(s)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("target",type=int)
    args = cli.parse_args()
    name,text = build(args.source,args.target)
    Path(name+".lean").write_text(text,encoding="utf8")
