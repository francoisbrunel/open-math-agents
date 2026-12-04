import BrancheGauche1039
import BrancheDroite1039
abbrev BordsBranchesCertifies6315.anchor := BordsBinaires1039.anchor
namespace BrancheGauche6315
theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ 1049, p.Prime → a p%p=BordsBinaires1039.anchor%p) :
    ¬∀ n, 0≤n → n≤6315 → ∃ p≤1583, p.Prime ∧ n%p=a p%p :=
  BrancheGauche1039.obstruction a (fun p hp prime => fixed p (by omega) prime)
end BrancheGauche6315
#print axioms BrancheGauche6315.obstruction
namespace BrancheDroite6315
theorem obstruction (a : ℕ → ℕ) (fixed : ∀ p ≤ 1051, p.Prime → a p%p=BordsBinaires1039.anchor%p) :
    ¬∀ n, 1≤n → n≤6316 → ∃ p≤1583, p.Prime ∧ n%p=a p%p :=
  BrancheDroite1039.obstruction a (fun p hp prime => fixed p (by omega) prime)
end BrancheDroite6315
#print axioms BrancheDroite6315.obstruction
