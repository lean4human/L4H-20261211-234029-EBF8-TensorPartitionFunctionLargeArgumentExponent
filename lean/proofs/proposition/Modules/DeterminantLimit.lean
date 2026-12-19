import CoefficientTransport
import CycleBlocks
import Inversion

open Equiv Finset Filter Matrix
open scoped BigOperators Topology

namespace TensorExponent

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]

theorem first_determinant_limit (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1) (k : ℕ)
    (hminimal : ∀ d<k, ¬ ∃ f : DegreeWeights A k d,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1)
    (hexists : ∃ f : DegreeWeights A k k,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1) :
    ∃ z : ℝ, 0<z ∧ Tendsto (fun x : ℝ => x^k * ∑ g : G, (χ g : ℝ) *
      (cycleMatrix (ρ g) x⁻¹).det⁻¹) atTop (𝓝 z) := by
  classical
  choose size label hs hf hc using fun g => exists_cycle_labels (ρ g)
  obtain ⟨z,hz,hl⟩ := first_signed_coefficient_limit ρ χ hχ label hs hf
    (fun g a b => (hc g a b).mp) k hminimal hexists
  refine ⟨z,hz,hl.congr' ?_⟩
  filter_upwards with x
  apply congrArg (fun y => x^k*y)
  apply Finset.sum_congr rfl
  intro g _
  rw [cycle_factorization (ρ g) x⁻¹ (label g) (hs g) (hf g) (fun a b => (hc g a b).mp)]

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]

omit [Fintype A] in

theorem cycleMatrix_eq (σ : Perm A) (x : ℝ) :
    cycleMatrix σ x = (1 : Matrix A A ℝ) - x • (σ⁻¹).permMatrix ℝ := by
  ext i j
  simp [cycleMatrix, Matrix.one_apply, Equiv.eq_symm_apply, PEquiv.toMatrix_apply, eq_comm]

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]

theorem inverse_cycle_det (σ : Perm A) (x : ℝ) (hx : x≠0) :
    (cycleMatrix σ x).det = (-x)^Fintype.card A * (Perm.sign σ : ℝ) *
      (cycleMatrix σ⁻¹ x⁻¹).det := by
  rw [cycleMatrix_eq, cycleMatrix_eq, determinant_factor _ _ hx, inv_inv, Perm.sign_inv]

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]

theorem inverted_sum (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1)
    (hsign : ∀ g, (Perm.sign (ρ g) : ℝ)=(χ g : ℝ))
    (k : ℕ) (x : ℝ) (hx : x≠0) :
    x^(Fintype.card A+k) * (∑ g : G, (cycleMatrix (ρ g) x).det⁻¹) =
      (-1 : ℝ)^Fintype.card A * (x^k * ∑ g : G, (χ g : ℝ) *
        (cycleMatrix (ρ g) x⁻¹).det⁻¹) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => (-1 : ℝ)^Fintype.card A *
    (x^k * ((χ g : ℝ) * (cycleMatrix (ρ g) x⁻¹).det⁻¹)))]
  apply Finset.sum_congr rfl
  intro g _
  rw [inverse_cycle_det (ρ g) x hx, hsign]
  simp only [Equiv.inv_apply, map_inv]
  have hchi (g : G) : (χ g : ℝ)⁻¹ = (χ g : ℝ) := by
    rcases hχ g with h|h <;> simp [h]
  have hi : χ g⁻¹ = χ g := by
    have hh : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases hχ g with h|h <;> rw [h] at hh ⊢ <;> linarith
  rw [hi, _root_.mul_inv_rev, _root_.mul_inv_rev, neg_eq_neg_one_mul, mul_pow, _root_.mul_inv_rev, hchi]
  have hpow : ((-1 : ℝ)^Fintype.card A)⁻¹ = (-1 : ℝ)^Fintype.card A := by rw [← inv_pow]; norm_num
  rw [hpow, pow_add]
  field_simp

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [DecidableEq A]

theorem partition_limit (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1)
    (hsign : ∀ g, (Perm.sign (ρ g) : ℝ)=(χ g : ℝ)) (k : ℕ)
    (hminimal : ∀ d<k, ¬ ∃ f : DegreeWeights A k d,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1)
    (hexists : ∃ f : DegreeWeights A k k,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1) :
    ∃ z : ℝ, z≠0 ∧ Tendsto (fun x : ℝ =>
      x^(Fintype.card A+k) * ((∑ g : G, (cycleMatrix (ρ g) x).det⁻¹) / Fintype.card G))
      atTop (𝓝 z) := by
  obtain ⟨z,hz,hl⟩ := first_determinant_limit ρ χ hχ k hminimal hexists
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(-1 : ℝ)^Fintype.card A*z / Fintype.card G, div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz.ne') hn,?_⟩
  have hh := ((tendsto_const_nhds (x := (-1 : ℝ)^Fintype.card A)).mul hl).div_const (Fintype.card G : ℝ)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← mul_div_assoc, inverted_sum ρ χ hχ hsign k x hx.ne']

end TensorExponent
