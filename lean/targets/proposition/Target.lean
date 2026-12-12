import Mathlib

/-- The ideals of `S` with minimum zero, represented as subsets of `ℕ`. -/
def casabellaQ62NormalizedIdeals (S : AddSubmonoid ℕ) : Set (Set ℕ) :=
  {I | 0 ∈ I ∧ ∀ a ∈ I, ∀ s ∈ S, a + s ∈ I}

/-- The inclusion-order variant immediately following Question 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ S T : AddSubmonoid ℕ,
    Set.Finite {n : ℕ | n ∉ S} →
    Set.Finite {n : ℕ | n ∉ T} →
    (∃ e : ↥(casabellaQ62NormalizedIdeals S) ≃ ↥(casabellaQ62NormalizedIdeals T),
      ∀ I J : ↥(casabellaQ62NormalizedIdeals S),
        I.val ⊆ J.val ↔ (e I).val ⊆ (e J).val) →
    S = T
