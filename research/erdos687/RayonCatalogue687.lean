import RayonUnite687
import InverseNatif687

namespace RayonCatalogue687

noncomputable def radius (x : ℕ) : ℕ := sSup {r | RayonUnite687.good x r}

theorem le_Y {x r : ℕ} (h : RayonUnite687.good x r) : r ≤ Erdos687.Y x := by
  apply Transfert687.le_Y_of_covered
  obtain ⟨a, all⟩ := RayonUnite687.first_half h
  refine ⟨a, ?_⟩
  intro n hn
  obtain ⟨p, hp, hit⟩ := all n hn
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
  exact ⟨p, le, prime, hit⟩

theorem le_radius {x r : ℕ} (h : RayonUnite687.good x r) : r ≤ radius x :=
  le_csSup (show BddAbove {r | RayonUnite687.good x r} from ⟨Erdos687.Y x, fun _ hr => le_Y hr⟩) h

theorem close_center {x r q : ℕ} (h : RayonUnite687.good x r) (hq : q.Prime) (fresh : x < q) :
    2*r+1 ≤ Erdos687.Y q := by
  obtain ⟨a, only⟩ := h
  apply Transfert687.le_Y_of_covered
  refine ⟨fun p => if p=q then r+1 else a p, ?_⟩
  intro n hn
  by_cases central : n=r+1
  · refine ⟨q, le_rfl, hq, ?_⟩
    subst n
    change (r+1)%q = (if q=q then r+1 else a q)%q
    rw [if_pos rfl]
  · have exists_hit := mt (only n hn).mp central
    push Not at exists_hit
    obtain ⟨p, hp, hit⟩ := exists_hit
    obtain ⟨cap, prime⟩ := Nat.mem_primesLE.mp hp
    refine ⟨p, cap.trans fresh.le, prime, ?_⟩
    change n%p = (if p=q then r+1 else a p)%p
    simpa only [if_neg (ne_of_lt (cap.trans_lt fresh))] using hit

theorem attained (x : ℕ) : RayonUnite687.good x (radius x) := by
  apply Nat.sSup_mem (s := {r | RayonUnite687.good x r})
  · refine ⟨0, fun _ => 0, ?_⟩
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    have eqn : n=1 := by omega
    subst n
    refine ⟨fun _ => rfl, fun _ p hp => ?_⟩
    simp [Nat.mod_eq_of_lt (Nat.mem_primesLE.mp hp).2.one_lt]
  · exact ⟨Erdos687.Y x, fun _ hr => le_Y hr⟩

theorem radius_le_Y (x : ℕ) : radius x ≤ Erdos687.Y x := le_Y (attained x)

theorem double_radius {x q : ℕ} (hq : q.Prime) (fresh : x < q) :
    2*radius x+1 ≤ Erdos687.Y q := close_center (attained x) hq fresh

end RayonCatalogue687
#print axioms RayonCatalogue687.le_Y
#print axioms RayonCatalogue687.le_radius
#print axioms RayonCatalogue687.close_center
#print axioms RayonCatalogue687.radius_le_Y
#print axioms RayonCatalogue687.double_radius
