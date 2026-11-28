import ReconstructionBande687
import InverseNatif687

namespace CritereAminci687
open Finset ReconstructionBande687

def load (x : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (x.primesLE.filter fun p => n%p = a p%p).card

/-- A common test at the deletion rates on the specified fixed grid
certifies an upper bound on the actual catalogue quantity Erdos687.Y. -/
theorem upper (ts : List ℝ) (distinct : ts.Nodup)
    (rates : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) :
    ∃ w : ℝ → ℝ, ∀ x H : ℕ,
      (∀ a : ℕ → ℕ, (H : ℝ)*ts.prod <
        ∑ t ∈ ts.toFinset, w t * ∑ n ∈ Icc 1 H, t^(load x a n)) →
      Erdos687.Y x < H := by
  classical
  obtain ⟨w,rep⟩ := representation ts distinct
  refine ⟨w,?_⟩
  intro x H test
  by_contra! le
  obtain ⟨a,covered⟩ := Extension687.optimal_cover x
  have live (n : ℕ) (hn : n ∈ Icc 1 H) : load x a n ≠ 0 := by
    obtain ⟨one,high⟩ := mem_Icc.mp hn
    obtain ⟨p,px,pr,hit⟩ := covered n (mem_Icc.mpr ⟨one,high.trans le⟩)
    exact (card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨px,pr⟩,hit⟩⟩).ne'
  have zeros : (∑ n ∈ Icc 1 H, (1:ℝ)*impulse (load x a n)) = 0 :=
    sum_eq_zero fun n hn => by simp [impulse,live n hn]
  have estimate := recover (Icc 1 H) (load x a) (fun _ => 1) ts rates ts.toFinset w rep
  rw [zeros] at estimate
  simp only [one_mul,zero_sub,abs_neg,abs_one,sum_const,nsmul_eq_mul,mul_one,
    Nat.card_Icc, Nat.add_sub_cancel] at estimate
  exact (not_lt_of_ge ((le_abs_self _).trans estimate)) (test a)

end CritereAminci687
#print axioms CritereAminci687.upper
