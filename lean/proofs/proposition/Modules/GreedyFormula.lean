import Correction
import GreedyBound

open Finset
open scoped BigOperators

namespace TensorExponent

theorem cheaper_succ (T : ℕ → ℕ) (i : ℕ) :
    cheaper T (i+1)=cheaper T i+(i+1)*T (i+1) := by
  unfold cheaper
  rw [Finset.sum_range_succ]

theorem cheaper_mono (T : ℕ → ℕ) : Monotone (cheaper T) := by
  intro i j hij
  unfold cheaper
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun _ _ _ => Nat.zero_le _)

theorem greedy_full (T : ℕ → ℕ) (k i : ℕ) (h : cheaper T (i+1)≤k) :
    min (T (i+1)) ((k-cheaper T i)/(i+1)) = T (i+1) := by
  rw [cheaper_succ] at h
  apply min_eq_left
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_comm]
  omega

theorem greedy_empty (T : ℕ → ℕ) (k i : ℕ) (h : k≤cheaper T i) :
    min (T (i+1)) ((k-cheaper T i)/(i+1)) = 0 := by
  rw [Nat.sub_eq_zero_of_le h, Nat.zero_div, min_zero]

end TensorExponent

namespace TensorExponent

theorem greedy_partial (T : ℕ → ℕ) (k i : ℕ)
    (h : k<cheaper T (i+1)) :
    min (T (i+1)) ((k-cheaper T i)/(i+1)) = (k-cheaper T i)/(i+1) := by
  apply min_eq_right
  rw [cheaper_succ] at h
  by_cases hc : cheaper T i ≤ k
  · apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hc)]

theorem greedy_at_threshold (T : ℕ → ℕ) (k i : ℕ) (hi : i<k)
    (hl : cheaper T i≤k) (hr : k<cheaper T (i+1)) :
    greedyCount T k = 1 + (∑ j ∈ range i, T (j+1)) + (k-cheaper T i)/(i+1) := by
  unfold greedyCount
  have he : (∑ j ∈ range k, min (T (j+1)) ((k-cheaper T j)/(j+1))) =
      ∑ j ∈ range (i+1), min (T (j+1)) ((k-cheaper T j)/(j+1)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hn
    have h : i+1≤j := by
      simpa [Finset.mem_range, not_lt] using hn
    exact greedy_empty T k j (hr.le.trans (cheaper_mono T h))
  rw [he, Finset.sum_range_succ, greedy_partial T k i hr]
  have hf : (∑ j ∈ range i, min (T (j+1)) ((k-cheaper T j)/(j+1))) =
      ∑ j ∈ range i, T (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact greedy_full T k j ((cheaper_mono T (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hl)
  rw [hf]
  omega

end TensorExponent

namespace TensorExponent

theorem maximum_unfold (T : ℕ → ℕ) (s k : ℕ) :
    maximum T s k = 1+(s-1)*k +
      ∑ i ∈ range k, min (T (i+1)) ((k-cheaper T i)/(i+1)) := by
  unfold maximum greedyCount
  omega

end TensorExponent

namespace TensorExponent

theorem greedy_all (T : ℕ → ℕ) (k : ℕ) (h : cheaper T k≤k) :
    greedyCount T k = 1+∑ j ∈ range k, T (j+1) := by
  unfold greedyCount
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact greedy_full T k j ((cheaper_mono T (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans h)

theorem greedy_threshold_exists (T : ℕ → ℕ) (k : ℕ) (h : k<cheaper T k) :
    ∃ i<k, cheaper T i≤k ∧ k<cheaper T (i+1) := by
  let j := Nat.find (show ∃ j, k<cheaper T j from ⟨k,h⟩)
  have hj : k<cheaper T j := Nat.find_spec (show ∃ j, k<cheaper T j from ⟨k,h⟩)
  have hle : j≤k := Nat.find_min' (show ∃ j, k<cheaper T j from ⟨k,h⟩) h
  have hpos : 0<j := by
    by_contra hn
    have hz : j=0 := by omega
    rw [hz] at hj
    simp [cheaper] at hj
  refine ⟨j-1,by omega,?_,by simpa [Nat.sub_add_cancel hpos] using hj⟩
  apply Nat.le_of_not_gt
  exact Nat.find_min (show ∃ j, k<cheaper T j from ⟨k,h⟩) (by omega)

end TensorExponent

namespace TensorExponent

theorem greedy_counts_bound (T a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i, a i≤T i)
    (hb : ∑ i ∈ range k, (i+1)*a (i+1) ≤ k) :
    1+∑ i ∈ range k, a (i+1) ≤ greedyCount T k := by
  by_cases h : cheaper T k≤k
  · rw [greedy_all T k h]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ha (i+1)) 1
  · obtain ⟨i,hi,hl,hr⟩ := greedy_threshold_exists T k (Nat.lt_of_not_ge h)
    rw [greedy_at_threshold T k i hi hl hr]
    let t := i+1
    let D := ∑ j ∈ range i, (t-(j+1))*T (j+1)
    have hp (j : ℕ) : t*a (j+1) ≤ (j+1)*a (j+1) + (t-(j+1))*a (j+1) := by
      calc
        _ ≤ ((j+1)+(t-(j+1)))*a (j+1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := Nat.add_mul _ _ _
    have hsum : t*(∑ j ∈ range k, a (j+1)) ≤
        (∑ j ∈ range k, (j+1)*a (j+1)) + ∑ j ∈ range k, (t-(j+1))*a (j+1) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hp j
    have hd : (∑ j ∈ range k, (t-(j+1))*a (j+1)) ≤ D := by
      have he : (∑ j ∈ range k, (t-(j+1))*a (j+1)) =
          ∑ j ∈ range i, (t-(j+1))*a (j+1) := by
        symm
        apply Finset.sum_subset (Finset.range_mono hi.le)
        intro j _ hj
        have hj' : i≤j := by simpa [Finset.mem_range, not_lt] using hj
        rw [Nat.sub_eq_zero_of_le (show t≤j+1 by omega),zero_mul]
      rw [he]
      exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ha (j+1))
    have hD : t*(∑ j ∈ range i, T (j+1)) = cheaper T i + D := by
      unfold cheaper D
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [← Nat.add_mul, Nat.add_sub_of_le (show j+1≤t by omega)]
    have hc : t*(∑ j ∈ range k, a (j+1)) ≤ k+D := by omega
    have hdiv := Nat.mod_add_div (k-cheaper T i) t
    have hmod := Nat.mod_lt (k-cheaper T i) (show 0<t by omega)
    by_contra hn
    have hlt : (∑ j ∈ range i, T (j+1)) + (k-cheaper T i)/t + 1 ≤
        ∑ j ∈ range k, a (j+1) := by dsimp [t] at *; omega
    have hmul := Nat.mul_le_mul_left t hlt
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one,hD] at hmul
    omega

end TensorExponent

namespace TensorExponent

theorem greedy_budget (T : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ range k, (j+1)*min (T (j+1)) ((k-cheaper T j)/(j+1)))≤k := by
  by_cases h : cheaper T k≤k
  · have he : (∑ j ∈ range k, (j+1)*min (T (j+1)) ((k-cheaper T j)/(j+1)))=cheaper T k := by
      change _ = ∑ j ∈ range _, (j+1)*T (j+1)
      apply Finset.sum_congr rfl
      intro j hj
      rw [greedy_full T k j ((cheaper_mono T (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans h)]
    exact he.trans_le h
  · obtain ⟨i,hi,hl,hr⟩ := greedy_threshold_exists T k (Nat.lt_of_not_ge h)
    have he : (∑ j ∈ range k, (j+1)*min (T (j+1)) ((k-cheaper T j)/(j+1))) =
        ∑ j ∈ range (i+1), (j+1)*min (T (j+1)) ((k-cheaper T j)/(j+1)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hle : i+1≤j := by simpa [Finset.mem_range, not_lt] using hj
      rw [greedy_empty T k j (hr.le.trans (cheaper_mono T hle)),mul_zero]
    rw [he, Finset.sum_range_succ, greedy_partial T k i hr]
    have hf : (∑ j ∈ range i, (j+1)*min (T (j+1)) ((k-cheaper T j)/(j+1))) = cheaper T i := by
      change _ = ∑ j ∈ range _, (j+1)*T (j+1)
      apply Finset.sum_congr rfl
      intro j hj
      rw [greedy_full T k j ((cheaper_mono T (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hl)]
    rw [hf]
    have hd := Nat.mul_div_le (k-cheaper T i) (i+1)
    have hd' : (i+1)*((k-cheaper T i)/(i+1)) ≤ k-cheaper T i := by simpa [Nat.mul_comm] using hd
    omega

end TensorExponent

namespace TensorExponent

theorem greedy_selection (T : ℕ → ℕ) (k : ℕ) :
    ∃ a : ℕ → ℕ, (∀ i, a i≤T i) ∧
      (∑ i ∈ range k, (i+1)*a (i+1))≤k ∧
      1+∑ i ∈ range k, a (i+1) = greedyCount T k := by
  let a (i : ℕ) := min (T i) ((k-cheaper T (i-1))/i)
  refine ⟨a, fun _ => min_le_left _ _, ?_, ?_⟩
  · simpa [a] using greedy_budget T k
  · simp [greedyCount,a]

end TensorExponent
