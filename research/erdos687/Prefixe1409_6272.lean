import Mathlib.Tactic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorial.Basic

namespace Prefixe1409_6272
open Finset
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def sites : Finset ℕ := {66,212,320,630,960,1044,1236,1734,2262,2430,
  2676,2744,2784,2816,2870,3000,3080,3542,3666,4260,4770,6002,6200,
  6212,6216,6234,6266,6272}
def late : Finset ℕ := {1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583}
private def factor (n : ℕ) : ℕ := (0x20c20024c20c22c20020c20021420c21c20020c21420020c20021c20c20025c20c27421420c20022c20c21420020c21c29420c24420020c22c21420c24c20020c21420020c20020020c20020020c21c21420c20023420c21421c20c20027c20c20020020c20021420c22c20020c21420020c20020020c20021c20c23421420c2442 >>> (6*(n-1410)))%64
private def commonMultiple : ℕ := 0x25d25ed1de63e4f9eed9b7e46269c2c29a4b44d65b26bc564e9c8ec381af17aad2e769611846f83d234109290e3466b03c98bc34eceafdeec1440ed2fb05cb3d1a54d173890ed98a508e1b043dc083fe1d3340081430b1c767dda38598f38dda717d37ed165f7ac00469beae1be70d923ff5e222911dad9eca6ce6b84f4f813be19359076b6cacff5fe4f3bb6ed417c6b177d311b3b5c09138d3b594a437e3d3d981edea69f1972c79d96bcf587e2c6a85133da64246f4ef85fb040de190bdd80f4a18cfb68b11be8f672cf1efaff3768cfd6c1a7077ea13fb6b6d1db261844714a36382fcb3d6d37de2ba50d2cf6e2c1985548d07dfe00d6b4d400
def earlyResidue : ℕ := 0xba8e3281c59c6e6b66163bac49432964e7c40bca04cf87de51fad00dc958ae2c863db0836bf2bba97076b9f28da1c563ce8511ed0e19b055d3743d367f0c0f084868e689e86f66fce895c64a7c928a35446aa44718e559d00a1cb7a1b7f6ca36a62bbf4cafb531c27607262296d146e6747dc8155baad7cb20ec458837293d1aec43c581d0bce15a3246b26f85f5940fdd198625b23afdd35781a9f48d940de0e250a18dc8be569a3abaab7f692d5d7b4e849bc8063342c42e8e64dd167edb66af02ac1259d8d389d40d1e1f5c2d0418bd78defa95e4c41ba5e2bb45cde4189cc21af68a5bf52b9a43b912e7417d51fb8fb6a02757ed3aad53c3cc79a57eef4cfb178fd4a4a1ed00eefe05399b0d61f2567e86ad6b7b

private theorem bounds : ∀ n∈sites, 1≤n ∧ n≤6272 ∧ n≤earlyResidue := by decide +kernel
private theorem earlier : ∀ n∈sites, Nat.gcd (earlyResidue-n) commonMultiple=1 := by
  decide +kernel
private theorem distinct_sites : ∀ p∈late, (sites.image (fun n => n%p)).card=sites.card := by
  decide +kernel
private theorem small_factors : (List.range' 1 1409).all
    (fun n => decide (commonMultiple%n=0))=true := by decide +kernel
private theorem late_cases : (List.range' 1410 174).all (fun n =>
    decide (n∈late ∨ (1<factor n ∧ factor n<n ∧ n%factor n=0)))=true := by decide +kernel
private theorem contains_late (n : ℕ) (pr : n.Prime) (lo : 1409<n) (hi : n≤1583) : n∈late := by
  have h := of_decide_eq_true (List.all_eq_true.mp late_cases n (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  rcases h with yes|⟨low,high,fac⟩
  · exact yes
  · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero fac) with one|eqn <;> omega
private theorem size : late.card<sites.card := by decide +kernel

/-- Whatever residues are chosen for the final 27 primes, they cannot
extend this particular early assignment to the next site. -/
theorem obstruction (f : ℕ → ℕ) (fixed : ∀ p≤1409, p.Prime → f p%p=earlyResidue%p) :
    ¬(∀ n, 1≤n → n≤6272 → ∃ p≤1583, p.Prime ∧ n%p=f p%p) := by
  classical
  intro all
  have late_witness (a : sites) : ∃ p∈late, a.val%p=f p%p := by
    obtain ⟨lo,hi,bound⟩ := bounds a a.property
    obtain ⟨p,hp,pr,hit⟩ := all a lo hi
    by_cases small : p≤1409
    · have dvd := (Nat.modEq_iff_dvd' bound).mp (hit.trans (fixed p small pr))
      have fac := of_decide_eq_true (List.all_eq_true.mp small_factors p
          (List.mem_range'_1.mpr ⟨pr.pos,by omega⟩))
      have both := Nat.dvd_gcd dvd (Nat.dvd_of_mod_eq_zero fac)
      rw [earlier a a.property] at both
      exact (pr.not_dvd_one both).elim
    · exact ⟨p,contains_late p pr (by omega) hp,hit⟩
  choose label valid hits using late_witness
  let g (n : ℕ) := if h : n∈sites then label ⟨n,h⟩ else 0
  have inside (n) (h : n∈sites) : g n∈late := by simpa [g,h] using valid ⟨n,h⟩
  have eqn (n) (h : n∈sites) : n%(g n)=f (g n)%(g n) := by simpa [g,h] using hits ⟨n,h⟩
  apply (not_le_of_gt size)
  apply card_le_card_of_injOn g inside
  intro a ha b hb same
  have one := eqn a ha
  rw [same] at one
  exact (card_image_iff.mp (distinct_sites _ (inside b hb))) ha hb (one.trans (eqn b hb).symm)

end Prefixe1409_6272
#print axioms Prefixe1409_6272.obstruction
