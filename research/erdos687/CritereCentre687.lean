import CarreCentre687
import FenetreCentre687

namespace CritereCentre687
open Finset

theorem at_height {x y z T H : ℕ} (a : ℕ → ℕ) {c B : ℝ} (cp : 0<c) (bp : 0<B)
    (hz : 2≤z) (zx : z≤x) (xy : x≤y) (tp : 0<T) (th : T≤H) (xh : x≤2*H)
    (short : H≤x*x) (span : (H:ℝ)≤B*T) (raw : (T:ℝ)≤(z:ℝ)^2/(Real.log z)^2)
    (logs : (Real.log (z:ℝ))^3≤z) (iter : 0<Real.log (Real.log (z:ℝ)))
    (cover : ∀ n ∈ Icc 1 H, ∃ p ∈ x.primesLE, n%p=a p%p)
    (source : ∀ b, c*(T:ℝ)*Real.log (Real.log (z:ℝ))/(Real.log z)^2 ≤
      (CentreSurPrimes687.survivors z T b).card)
    (fresh : ((4*B+64*B^2)/c)*z/(Real.log z*Real.log (Real.log (z:ℝ))) <
      ((y.primesLE\x.primesLE).card:ℝ)) :
    RayonUnite687.good y ((H-T)/2) := by
  classical
  obtain ⟨S,b,sub,sc,geo⟩ := FenetreCentre687.window a th (z := z)
  let U := CentreSurPrimes687.survivors z H a
  let P := x.primesLE\z.primesLE
  let Q := y.primesLE\x.primesLE
  have pop := source b
  rw [← sc] at pop
  have lp : 0<Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have tpos : (0:ℝ)<T := by exact_mod_cast tp
  have spos : 0<(S.card:ℝ) := lt_of_lt_of_le (by positivity) pop
  have qpos : 0<Q.card := by
    change _ < (Q.card:ℝ) at fresh
    have positive : (0:ℝ)<Q.card := lt_of_le_of_lt (by positivity) fresh
    exact_mod_cast positive
  have domain : U ⊆ Ico 1 (1+H) := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨lo,by omega⟩
  have inside (p) (hp : p∈P) : z<p ∧ p.Prime := by
    obtain ⟨pin,out⟩ := mem_sdiff.mp hp
    have prime := (Nat.mem_primesLE.mp pin).2
    exact ⟨lt_of_not_ge (fun le => out (Nat.mem_primesLE.mpr ⟨le,prime⟩)),prime⟩
  have pcap : P.card ≤ 2*H := by
    have inc : P ⊆ Icc 1 x := by
      intro p hp
      obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact mem_Icc.mpr ⟨pr.pos,cap⟩
    have len := card_le_card inc
    simpa using len.trans (show (Icc 1 x).card ≤ 2*H by simpa using xh)
  have eqn := CarreCentre687.square a sub domain hz inside
  have main := CarreCentre687.source_budget (Nat.cast_nonneg H) tpos
    (show (0:ℝ)<z by exact_mod_cast (show 0<z by omega)) lp iter spos cp bp span raw logs pop
    (eqn.trans (by linarith [show (P.card:ℝ) ≤ 2*(H:ℝ) by exact_mod_cast pcap]))
  have bound := (div_lt_iff₀ spos).mp (main.trans_lt fresh)
  have budget : (∑ p ∈ P, EnergieCentre687.hits S a p * EnergieCentre687.hits U a p) <
      S.card*Q.card := by
    rw [mul_comm]
    exact_mod_cast bound
  apply CentreSurPrimes687.plant a zx xy short cover sub geo (e := Q.card-1) (by dsimp [Q] at *; omega)
  simpa only [Nat.sub_add_cancel qpos] using budget

end CritereCentre687
#print axioms CritereCentre687.at_height
