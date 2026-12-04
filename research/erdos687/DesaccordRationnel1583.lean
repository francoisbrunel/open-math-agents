import Plein1583_6299

namespace DesaccordRationnel1583
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev A := Plein1583_6299.At250.residue
private def groups : List (List ℕ) := [
    [37,41,43,47],
    [53,59,61,67],
    [71,73,79,83],
    [89,97,101,103],
    [107,109,113,127],
    [131,137,139,149],
    [151,157,163],
    [167,173,179],
    [181,191,193],
    [197,199,211,223],
    [227,229,233],
    [239,241,251],
    [257,263,269],
    [271,277,281,283],
    [293,307,311],
    [313,317,331],
    [337,347,349],
    [353,359,367],
    [373,379,383],
    [389,397,401],
    [409,419,421],
    [431,433,439],
    [443,449,457],
    [461,463,467],
    [479,487,491],
    [499,503,509],
    [521,523,541],
    [547,557,563],
    [569,571],
    [577,587,593],
    [599,601,607],
    [613,617,619],
    [631,641,643],
    [647,653,659],
    [661,673,677],
    [683,691,701],
    [709,719,727],
    [733,739,743],
    [751,757,761],
    [769,773,787]]
private def packet (i : Fin 40) := groups[i.val]!
private def modulus : List ℕ → ℕ
  | [] => 1
  | p::ps => p.lcm (modulus ps)

private theorem combine {a b : ℕ} (ps : List ℕ) (h : ∀ p∈ps,a ≡ b [MOD p]) :
    a ≡ b [MOD modulus ps] := by
  have joint {v : ℕ} (qs : List ℕ) (all : ∀ p∈qs,p∣v) : modulus qs ∣ v := by
    induction qs with
    | nil => exact one_dvd _
    | cons p qs ih =>
      exact Nat.lcm_dvd (all p (by simp)) (ih (fun q hq => all q (by simp [hq])))
  rcases le_total a b with hab|hba
  · exact (Nat.modEq_iff_dvd' hab).mpr (joint ps (fun p hp => (h p hp).dvd'))
  · exact ((Nat.modEq_iff_dvd' hba).mpr (joint ps (fun p hp => (h p hp).symm.dvd'))).symm

private theorem screened : ∀ i : Fin 40, ∀ j : Fin 32,
    6299*(j.val+1)<((j.val+1)*(A%(modulus (packet i))))%(modulus (packet i)) := by
  decide +kernel

private theorem separate : ∀ i j : Fin 40, i≠j → ∀ p∈packet i, p∉packet j := by
  decide +kernel

private theorem band : ∀ i : Fin 40, ∀ p∈packet i, 31<p ∧ p≤797 ∧ p.minFac=p ∧ 1<p := by
  decide +kernel

private theorem minsum : ∑ i : Fin 40, 1000000/(packet i).getLast! = 160963 := by
  decide +kernel

private theorem monotonePacket : ∀ i : Fin 40, ∀ p∈packet i,
    1000000/(packet i).getLast! ≤ 1000000/p := by decide +kernel

/-- For the certified length-6299 cover every bounded rational center
misses forty distinct middle primes with large reciprocal weight. -/
theorem discord {b d : ℕ} (pos : 0<d) (small : d≤32) (height : b≤6299*d) :
    ∃ S : Finset ℕ, S.card=40 ∧ (∀ p∈S, 31<p ∧ p≤797 ∧ p.Prime ∧ ¬d*A ≡ b [MOD p]) ∧
      160963≤∑ p∈S,1000000/p := by
  classical
  have existsMiss (i : Fin 40) : ∃ p∈packet i, ¬d*A ≡ b [MOD p] := by
    by_contra! all
    let j : Fin 32 := ⟨d-1,by omega⟩
    have jd : j.val+1=d := by dsimp [j]; omega
    have bound := screened i j
    rw [jd,Nat.mul_mod_mod] at bound
    have same := combine (packet i) all
    change (d*A)%(modulus (packet i))=b%(modulus (packet i)) at same
    have le := Nat.mod_le b (modulus (packet i))
    omega
  choose pick inside missed using existsMiss
  have inj : Function.Injective pick := by
    intro i j eqn
    by_contra diff
    exact separate i j diff _ (inside i) (by simpa only [eqn] using inside j)
  refine ⟨univ.image pick,by simp [card_image_of_injective _ inj],?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨lo,hi,mf,one⟩ := band i _ (inside i)
    have prime := Nat.minFac_prime (by omega : pick i ≠ 1)
    rw [mf] at prime
    exact ⟨lo,hi,prime,missed i⟩
  · rw [sum_image (fun _ _ _ _ h => inj h),←minsum]
    exact sum_le_sum (fun i _ => monotonePacket i _ (inside i))

end DesaccordRationnel1583
#print axioms DesaccordRationnel1583.discord
