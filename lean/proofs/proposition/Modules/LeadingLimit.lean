import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Topology
open Filter Finset

namespace TensorExponent

variable {A : Type*} [Fintype A]

theorem leading_limit (degree : A → ℕ) (weight : A → ℝ) (k : ℕ)
    (hzero : ∀ d<k, ∑ a ∈ univ.filter (fun a => degree a=d), weight a = 0) :
    Tendsto (fun x : ℝ => x^k * ∑ a : A, weight a*(x⁻¹)^degree a) atTop
      (𝓝 (∑ a ∈ univ.filter (fun a => degree a=k), weight a)) := by
  classical
  let D := univ.image degree
  have hsum (x : ℝ) : (∑ a : A, weight a*(x⁻¹)^degree a) =
      ∑ d ∈ D, (∑ a ∈ univ.filter (fun a => degree a=d), weight a)*(x⁻¹)^d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := degree) (s := univ) (t := D) (f := fun a => weight a*(x⁻¹)^degree a) (fun a ha => by exact Finset.mem_image_of_mem _ ha)]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  have hterm (d : ℕ) : Tendsto (fun x : ℝ =>
      x^k * ((∑ a ∈ univ.filter (fun a => degree a=d), weight a)*(x⁻¹)^d)) atTop
      (𝓝 (if d=k then ∑ a ∈ univ.filter (fun a => degree a=k), weight a else 0)) := by
    by_cases h : d<k
    · simp [hzero d h, Nat.ne_of_lt h]
    · have hdk : k≤d := Nat.le_of_not_gt h
      let c := ∑ a ∈ univ.filter (fun a => degree a=d), weight a
      have hscale : (fun x : ℝ => x^k * (c*(x⁻¹)^d)) =ᶠ[atTop] (fun x => c*(x⁻¹)^(d-k)) := by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
        rw [show d=k+(d-k) by omega, pow_add]
        rw [show k+(d-k)-k=d-k by omega]
        have hh : x^k*(x⁻¹)^k=1 := by rw [← mul_pow,mul_inv_cancel₀ hx.ne',one_pow]
        calc
          _ = (x^k*(x⁻¹)^k)*(c*(x⁻¹)^(d-k)) := by ring
          _ = _ := by rw [hh,one_mul]
      by_cases he : d=k
      · subst d
        rw [ite_eq_left rfl]
        apply (tendsto_const_nhds (x := c)).congr'
        filter_upwards [hscale] with x hx
        simpa using hx.symm
      · have hp : d-k≠0 := by omega
        have hlim : Tendsto (fun x : ℝ => c*(x⁻¹)^(d-k)) atTop (𝓝 0) := by
          simpa only [zero_pow hp, mul_zero] using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.pow (d-k))
        rw [ite_eq_right he]
        exact hlim.congr' (hscale.symm)
  have hlim := tendsto_finsetSum D (fun d _ => hterm d)
  have htarget : (∑ d ∈ D, if d=k then ∑ a ∈ univ.filter (fun a => degree a=k), weight a else 0) =
      ∑ a ∈ univ.filter (fun a => degree a=k), weight a := by
    by_cases hk : k∈D
    · simp [hk]
    · have hfilter : univ.filter (fun a => degree a=k) = (∅ : Finset A) := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hk (Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩)
      simp [hfilter]
  rw [htarget] at hlim
  apply hlim.congr'
  filter_upwards with x
  rw [hsum,Finset.mul_sum]

end TensorExponent
