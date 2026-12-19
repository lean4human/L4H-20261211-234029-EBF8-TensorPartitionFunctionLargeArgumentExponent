import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

open Finset
open scoped BigOperators

namespace TensorExponent

-- A cardinality certificate for choosing objects with nonnegative integral costs.
theorem cheap_selection_bound {α : Type*} [Fintype α] [DecidableEq α]
    (cost : α → ℕ) (chosen : Finset α) (k t : ℕ)
    (hbudget : ∑ a ∈ chosen, cost a ≤ k) :
    t * chosen.card ≤ k + ∑ a ∈ (Finset.univ.filter fun a => cost a < t), (t-cost a) := by
  have hpoint (a : α) : t ≤ cost a + (t-cost a) := by omega
  have hs : t * chosen.card ≤ ∑ a ∈ chosen, (cost a + (t-cost a)) := by
    simpa [mul_comm] using (Finset.sum_le_sum fun a (_ : a∈chosen) => hpoint a)
  have hdiscount : ∑ a ∈ chosen, (t-cost a) ≤
      ∑ a ∈ (Finset.univ.filter fun a => cost a < t), (t-cost a) := by
    calc
      _ ≤ ∑ a : α, (t-cost a) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ ha
        have hle : t ≤ cost a := by
          apply Nat.le_of_not_gt
          intro h
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact Nat.sub_eq_zero_of_le hle
  rw [Finset.sum_add_distrib] at hs
  omega

theorem greedy_optimal {α : Type*} [Fintype α] [DecidableEq α]
    (cost : α → ℕ) (chosen greedy : Finset α) (k t : ℕ)
    (hbudget : ∑ a ∈ chosen, cost a ≤ k)
    (hcheap : ∀ a, cost a<t → a∈greedy)
    (hfill : ∀ a∈greedy, cost a≤t)
    (hrest : k < (∑ a ∈ greedy, cost a)+t) :
    chosen.card ≤ greedy.card := by
  have h := cheap_selection_bound cost chosen k t hbudget
  have hd : ∑ a ∈ (Finset.univ.filter fun a => cost a < t), (t-cost a) =
      ∑ a ∈ greedy, (t-cost a) := by
    apply Finset.sum_subset
    · intro a ha
      exact hcheap a (Finset.mem_filter.mp ha).2
    · intro a _ hn
      have hle : t ≤ cost a := by
        apply Nat.le_of_not_gt
        intro hlt
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)
      exact Nat.sub_eq_zero_of_le hle
  have heq : t*greedy.card = (∑ a ∈ greedy, cost a) + ∑ a ∈ greedy, (t-cost a) := by
    rw [← Finset.sum_add_distrib]
    have he : (∑ a ∈ greedy, (cost a + (t-cost a))) = ∑ _a ∈ greedy, t := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Nat.add_sub_of_le (hfill a ha)
    rw [he]
    simp [mul_comm]
  rw [hd] at h
  by_contra hn
  have hlt : greedy.card+1 ≤ chosen.card := by omega
  have hm := Nat.mul_le_mul_left t hlt
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

end TensorExponent
