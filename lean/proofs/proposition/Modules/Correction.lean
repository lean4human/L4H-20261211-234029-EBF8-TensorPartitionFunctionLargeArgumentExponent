import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

open Finset
open scoped BigOperators

namespace TensorExponent

def cheaper (T : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, (j+1)*T (j+1)

def greedyCount (T : ℕ → ℕ) (k : ℕ) : ℕ :=
  1 + ∑ i ∈ range k, min (T (i+1)) ((k-cheaper T i)/(i+1))

def maximum (T : ℕ → ℕ) (s k : ℕ) : ℕ := 1+(s-1)*k+ (greedyCount T k-1)

theorem greedy_mono (T : ℕ → ℕ) : Monotone (greedyCount T) := by
  intro k l hkl
  unfold greedyCount
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ range k, min (T (i+1)) ((l-cheaper T i)/(i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      exact min_le_min_left _ (Nat.div_le_div_right (Nat.sub_le_sub_right hkl _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl) (fun _ _ _ => Nat.zero_le _)

theorem maximum_strict (T : ℕ → ℕ) {s : ℕ} (hs : 2 ≤ s) : StrictMono (maximum T s) := by
  intro k l hkl
  unfold maximum
  have hmono := greedy_mono T hkl.le
  have hp : 0 < s-1 := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left hkl hp
  omega

theorem correction_is_minimum {T : ℕ → ℕ} {s n : ℕ} (hs : 2 ≤ s) (_hn : 2 ≤ n) :
    let k := ((range n).filter (fun r => maximum T s r < n)).card
    (∀ r < k, maximum T s r < n) ∧ n ≤ maximum T s k := by
  dsimp only
  let k := ((range n).filter (fun r => maximum T s r < n)).card
  have hmono := maximum_strict T hs
  have hnmax : n ≤ maximum T s n := by
    unfold maximum
    have h : n ≤ (s-1)*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ s-1 by omega)
    omega
  have hk : k ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hr (r : ℕ) (hr : maximum T s r < n) : r < n := by
    by_contra h
    exact (not_lt_of_ge (hnmax.trans (hmono.monotone (Nat.le_of_not_gt h)))) hr
  have hdown (r : ℕ) (hrr : maximum T s r < n) : r+1 ≤ k := by
    have hsub : range (r+1) ⊆ (range n).filter (fun r => maximum T s r < n) := by
      intro a ha
      have ha' : a ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt ha' (hr r hrr)), lt_of_le_of_lt (hmono.monotone ha') hrr⟩
    simpa [k] using Finset.card_le_card hsub
  constructor
  · intro r hrk
    by_contra hnot
    have hsub : (range n).filter (fun r => maximum T s r < n) ⊆ range r := by
      intro a ha
      rw [Finset.mem_range]
      by_contra hgu
      have hge := hmono.monotone (Nat.le_of_not_gt hgu)
      exact hnot (lt_of_le_of_lt hge (Finset.mem_filter.mp ha).2)
    have hkr : k ≤ r := by simpa [k] using Finset.card_le_card hsub
    omega
  · by_contra h
    have hh := hdown k (Nat.lt_of_not_ge h)
    omega

end TensorExponent
