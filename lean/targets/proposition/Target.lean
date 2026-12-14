import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    (∃ ℓ : V ≃ {k : ℕ // 1 ≤ k ∧ k ≤ Fintype.card V},
      ∃ c : ℤ, ∀ v : V, ∑ u ∈ G.neighborFinset v, ((ℓ u).val : ℤ) = c) →
      ∀ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ),
        Fintype.card Γ = Fintype.card V →
          ∃ f : V → Γ,
            (∃ γ : Γ, ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = γ) ∧
              AddSubgroup.closure (Set.range (fun vw : V × V => f vw.1 - f vw.2)) = ⊤
