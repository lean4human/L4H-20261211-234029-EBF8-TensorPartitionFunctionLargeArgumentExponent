import DistinctWeights
import Mathlib.GroupTheory.Perm.Sign

open scoped BigOperators

namespace TensorExponent

theorem rankOne_good_iff {n : ℕ} (f : Fin n → ℕ) :
    (∀ σ : Equiv.Perm (Fin n), (∀ i, f (σ i) = f i) → Equiv.Perm.sign σ = 1) ↔
      Function.Injective f := by
  constructor
  · intro h i j hij
    by_contra hne
    have hs : ∀ a, f (Equiv.swap i j a) = f a := by
      intro a
      by_cases ha : a=i
      · subst a
        simp [hij]
      by_cases hb : a=j
      · subst a
        simp [hij]
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    have hh := h (Equiv.swap i j) hs
    rw [Equiv.Perm.sign_swap hne] at hh
    norm_cast at hh
  · intro h σ hσ
    have hh : σ=1 := by apply Equiv.ext; intro i; exact h (hσ i)
    simp [hh]

theorem rankOne_minimum (n : ℕ) :
    (∀ f : Fin n → ℕ, (∀ σ : Equiv.Perm (Fin n),
          (∀ i, f (σ i) = f i) → Equiv.Perm.sign σ=1) →
      n*(n-1)/2 ≤ ∑ i, f i) ∧
    (∃ f : Fin n → ℕ, (∀ σ : Equiv.Perm (Fin n),
          (∀ i, f (σ i)= f i) → Equiv.Perm.sign σ=1) ∧
      (∑ i, f i)=n*(n-1)/2) := by
  constructor
  · intro f h
    exact distinctWeight f ((rankOne_good_iff f).mp h)
  · refine ⟨Fin.val,(rankOne_good_iff Fin.val).mpr Fin.val_injective,?_⟩
    rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]

end TensorExponent
