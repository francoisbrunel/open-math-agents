import PrimesRares687
import Distribution687

/-! Finite form of Ford's divisor-prime correction in a progression
which has too few primes to prevent a covering. -/
namespace ComptageFord687
open Finset Distribution687 PrimesRares687
open scoped BigOperators

theorem divisor_budget {q b x y H : ℕ} (cop : q.Coprime b) (start : 2 ≤ q+b)
    (cutoff : y ≤ x) (room : q*H+b ≤ y^2) (long : Erdos687.Y x < H)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ y ∧ p ∣ q)
    (row : Assignment P) :
    (x.primesLE \ y.primesLE).card < (misses P (primeIndices q b y H) row).card := by
  classical
  by_contra! sparse
  obtain ⟨small,classes⟩ := ProgressionPremiere687.factor_classes cop
  obtain ⟨fresh,assigned⟩ := Extension687.assign_images _ _ id sparse
  let A (p : ℕ) := if h : p ∈ P then (row ⟨p,h⟩).val else if p ≤ y then small p else fresh p
  apply (Nat.not_le_of_gt long)
  apply Transfert687.le_Y_of_covered
  refine ⟨A,?_⟩
  intro n hn
  by_cases rare : n ∈ primeIndices q b y H
  · by_cases survives : n ∈ misses P (primeIndices q b y H) row
    · obtain ⟨p,mem,eq⟩ := assigned n survives
      obtain ⟨inside,out⟩ := mem_sdiff.mp mem
      obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp inside
      have late : ¬ p ≤ y := fun h => out (Nat.mem_primesLE.mpr ⟨h,pr⟩)
      have absent : p ∉ P := fun h => late (hp p h).2.1
      exact ⟨p,px,pr,by simpa [A,absent,late,eq] using (Nat.ModEq.refl n : n ≡ n [MOD p])⟩
    · have h : ¬ ∀ p : ↥P, n%p.val ≠ (row p).val :=
        fun h => survives (mem_filter.mpr ⟨rare,h⟩)
      push Not at h
      obtain ⟨p,hit⟩ := h
      obtain ⟨pr,py,_⟩ := hp p.val p.property
      refine ⟨p.val,py.trans cutoff,pr,?_⟩
      simpa [Nat.ModEq,A,p.property,Nat.mod_eq_of_lt (row p).isLt] using hit
  · let m := q*n+b
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    have low : 2 ≤ m := by
      have h := Nat.mul_le_mul_left q lo
      simp only [Nat.mul_one] at h
      dsimp [m]; omega
    have high : m ≤ y^2 := (Nat.add_le_add_right (Nat.mul_le_mul_left q hi) b).trans room
    have le : m.minFac ≤ y := by
      by_contra! big
      have pr : m.Prime := by
        by_contra nc
        have sq := Nat.minFac_sq_le_self (by omega : 0 < m) nc
        nlinarith [Nat.mul_self_lt_mul_self big]
      exact rare (mem_filter.mpr ⟨hn,pr,by simpa [pr.minFac_eq] using big⟩)
    have pr := Nat.minFac_prime (by omega : m ≠ 1)
    have hit := Nat.minFac_dvd m
    have absent : m.minFac ∉ P := by
      intro h
      have pq := (hp _ h).2.2
      have pb : m.minFac ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left pq n)).mp hit
      have one := Nat.dvd_gcd pq pb
      rw [cop.gcd_eq_one] at one
      exact pr.not_dvd_one one
    exact ⟨m.minFac,le.trans cutoff,pr,by simpa [A,absent,le] using classes n _ pr hit⟩

theorem averaged {q b x y H : ℕ} (cop : q.Coprime b) (start : 2 ≤ q+b)
    (cutoff : y ≤ x) (room : q*H+b ≤ y^2) (long : Erdos687.Y x < H)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ y ∧ p ∣ q) :
    ((x.primesLE \ y.primesLE).card+1) * (∏ p ∈ P, p) ≤
      (primeIndices q b y H).card * ∏ p ∈ P, (p-1) := by
  classical
  let S := primeIndices q b y H
  have bound := sum_le_sum (s := (univ : Finset (Assignment P)))
    (fun row _ => Nat.succ_le_of_lt (divisor_budget cop start cutoff room long P hp row))
  have count : Fintype.card (Assignment P) = ∏ p ∈ P, p := by
    simp only [Assignment,Fintype.card_pi,Fintype.card_fin]
    exact Finset.prod_coe_sort P (fun p : ℕ => p)
  have m := factorial_moment P S 1
  have term (T : Finset ℕ) (hT : T ∈ S.powersetCard 1) :
      (∏ p ∈ P, (allowed T p).card) = ∏ p ∈ P, (p-1) := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hT).2
    apply prod_congr rfl
    intro p pp
    simp [allowed_card _ (hp p pp).1.pos]
  have replaced := sum_congr rfl term
  rw [replaced] at m
  simp [card_powersetCard] at m
  calc
    _ = ∑ _row : Assignment P, ((x.primesLE \ y.primesLE).card+1) := by
      simp [count,mul_comm]
    _ ≤ ∑ row : Assignment P, (misses P S row).card := bound
    _ = _ := m

end ComptageFord687
#print axioms ComptageFord687.averaged
