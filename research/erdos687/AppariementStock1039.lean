import Mathlib.Logic.Equiv.Fintype

namespace AppariementStock1039

/-- In a stock with exactly as many sites as rows, single-hit rows
cover the stock only through a bijection. -/
theorem tight_bijection {m : ℕ} (hit : Fin m → Fin m → Prop)
    (unique : ∀ p t u, hit p t → hit p u → t=u)
    (cover : ∀ t, ∃ p, hit p t) :
    ∃ σ : Equiv.Perm (Fin m), ∀ p, hit p (σ p) := by
  classical
  let owner t := Classical.choose (cover t)
  have ok t : hit (owner t) t := Classical.choose_spec (cover t)
  have inj : Function.Injective owner := by
    intro t u e
    exact unique (owner u) t u (e ▸ ok t) (ok u)
  let owners := Equiv.ofBijective owner ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨owners.symm,fun p => ?_⟩
  have eqn : owner (owners.symm p) = p := owners.apply_symm_apply p
  exact (congrArg (fun q => hit q (owners.symm p)) eqn).mp (ok (owners.symm p))

/-- An injective triple matching extends to a full assignment of
representatives when both parts are indexed by the same finite type. -/
theorem three_way {m k : ℕ} (edge : Fin m → Fin m → Fin k → Prop)
    (single : ∀ p t u v, edge p t u → edge p t v → u=v) :
    (∃ σ : Equiv.Perm (Fin m), ∀ u, ∃ p, edge p (σ p) u) ↔
    ∃ f g : Fin k → Fin m, Function.Injective f ∧ Function.Injective g ∧
      ∀ u, edge (f u) (g u) u := by
  classical
  constructor
  · rintro ⟨σ,cover⟩
    let f u := Classical.choose (cover u)
    have ok u : edge (f u) (σ (f u)) u := Classical.choose_spec (cover u)
    have inj : Function.Injective f := by
      intro u v e
      exact single (f v) (σ (f v)) u v (e ▸ ok u) (ok v)
    exact ⟨f,σ ∘ f,inj,σ.injective.comp inj,ok⟩
  · rintro ⟨f,g,hf,hg,ok⟩
    obtain ⟨σ,extends'⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    exact ⟨σ,fun u => ⟨f u,by simpa only [extends'] using ok u⟩⟩

end AppariementStock1039
#print axioms AppariementStock1039.tight_bijection
#print axioms AppariementStock1039.three_way
