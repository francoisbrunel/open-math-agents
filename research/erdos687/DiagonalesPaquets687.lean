import Mathlib.Tactic

namespace DiagonalesPaquets687

/-- The two repeated prime directions force a genuine additive rectangle
whenever their product exceeds the range of the opposite sums. -/
theorem rectangle (p q a b c d H : ℕ) (pc : p.Coprime q) (short : 2*H<p*q)
    (ha : a≤H) (hb : b≤H) (hc : c≤H) (hd : d≤H)
    (ab : a ≡ b [MOD p]) (cd : c ≡ d [MOD p])
    (ac : a ≡ c [MOD q]) (bd : b ≡ d [MOD q]) :
    a+d=b+c := by
  have hp : a+d ≡ b+c [MOD p] := ab.add cd.symm
  have hq : a+d ≡ b+c [MOD q] := by simpa only [Nat.add_comm c b] using ac.add bd.symm
  exact ((Nat.modEq_and_modEq_iff_modEq_mul pc).mp ⟨hp,hq⟩).eq_of_lt_of_lt
    (by omega) (by omega)

/-- Two prime rectangles sharing a direction would identify distinct sites. -/
theorem excludes_six (p q r a b c d H : ℕ) (pq : p.Coprime q) (pr : p.Coprime r)
    (s : 2*H<p*q) (t : 2*H<p*r) (distinct : a ≠ b)
    (ha : a≤H) (hb : b≤H) (hc : c≤H) (hd : d≤H)
    (ab : a ≡ b [MOD p]) (cd : c ≡ d [MOD p])
    (ac : a ≡ c [MOD q]) (bd : b ≡ d [MOD q])
    (ad : a ≡ d [MOD r]) (bc : b ≡ c [MOD r]) : False := by
  have first := rectangle p q a b c d H pq s ha hb hc hd ab cd ac bd
  have second := rectangle p r a b d c H pr t ha hb hd hc ab cd.symm ad bc
  omega

end DiagonalesPaquets687
#print axioms DiagonalesPaquets687.rectangle
#print axioms DiagonalesPaquets687.excludes_six
