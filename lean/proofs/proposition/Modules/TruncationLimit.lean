import Truncation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid

open scoped BigOperators Topology
open Filter Finset

namespace TensorExponent

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem truncated_limit (length : C → ℕ) (hpos : ∀ c, 0<length c) (k : ℕ) :
    Tendsto (fun y : ℝ => truncated length k y) (𝓝 0) (𝓝 1) := by
  have h : Continuous (fun y : ℝ => truncated length k y) := by
    unfold truncated
    fun_prop
  have hzero : truncated length k (0:ℝ)=1 := by
    unfold truncated
    rw [Finset.sum_eq_single (fun _ => (0 : Fin (k+1)))]
    · simp
    · intro w _ hw
      have he : ∃ c, w c ≠ 0 := by
        by_contra h
        push Not at h
        exact hw (funext h)
      obtain ⟨c,hc⟩ := he
      have hlt : 0 < length c*(w c).val := Nat.mul_pos (hpos c) (Nat.pos_of_ne_zero (fun h => hc (Fin.ext h)))
      have hle := Finset.single_le_sum (f := fun c => length c*(w c).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      exact zero_pow (Nat.ne_of_gt (hlt.trans_le hle))
    · simp
  simpa [hzero] using h.continuousAt.tendsto (x := (0:ℝ))

omit [Fintype C] in

theorem denominator_remainder (length : C → ℕ) (hpos : ∀ c, 0<length c) (k : ℕ) (s : Finset C) :
    ∃ q : ℝ → ℝ, Continuous q ∧ ∀ y, (∏ c ∈ s, (1-y^(length c*(k+1)))) = 1+y^(k+1)*q y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | @insert c s hc ih =>
    obtain ⟨q,hq,he⟩ := ih
    let e := (length c-1)*(k+1)
    refine ⟨fun y => q y-y^e-y^(e+k+1)*q y, by fun_prop,?_⟩
    intro y
    rw [Finset.prod_insert hc,he,show length c*(k+1)=e+(k+1) by dsimp [e]; calc
      _ = ((length c-1)+1)*(k+1) := by rw [Nat.sub_add_cancel (hpos c)]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]]
    simp only [pow_add, e]
    ring

theorem truncated_error_atTop (length : C → ℕ) (hpos : ∀ c, 0<length c) (k : ℕ) :
    Tendsto (fun x : ℝ => x^k * ((∏ c : C, (1-(x⁻¹)^length c))⁻¹ -
        truncated length k x⁻¹)) atTop (𝓝 0) := by
  obtain ⟨q,hq,he⟩ := denominator_remainder length hpos k Finset.univ
  let d : ℝ → ℝ := fun y => ∏ c : C, (1-y^length c)
  have hdcont : Continuous d := by unfold d; fun_prop
  have hd0 : d 0 = 1 := by simp [d,fun c => Nat.ne_of_gt (hpos c)]
  have hd : Tendsto (fun x : ℝ => d x⁻¹) atTop (𝓝 1) := by
    simpa [hd0, Function.comp_def] using hdcont.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hq' : Tendsto (fun x : ℝ => q x⁻¹) atTop (𝓝 (q 0)) :=
    hq.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hlim : Tendsto (fun x : ℝ => -(x⁻¹*q x⁻¹)/(d x⁻¹)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (tendsto_inv_atTop_zero.mul hq').neg.div hd (by norm_num)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), hd.eventually_ne (by norm_num : (1:ℝ)≠0)] with x hx hdx
  have h := truncated_mul length k x⁻¹
  rw [he] at h
  change truncated length k x⁻¹ * d x⁻¹ = 1 + (x⁻¹)^(k+1)*q x⁻¹ at h
  have hxne : x≠0 := by linarith
  have hscale : x^k * (x⁻¹)^(k+1) = x⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxne, one_pow, one_mul]
  change -(x⁻¹*q x⁻¹)/(d x⁻¹) = x^k * ((d x⁻¹)⁻¹-truncated length k x⁻¹)
  symm
  apply (eq_div_iff hdx).mpr
  rw [mul_assoc, sub_mul, inv_mul_cancel₀ hdx,h]
  rw [show 1-(1+(x⁻¹)^(k+1)*q x⁻¹) = -((x⁻¹)^(k+1)*q x⁻¹) by ring, mul_neg, ← mul_assoc, hscale]

end TensorExponent
