import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix Equiv

namespace TensorExponent

variable {A R : Type*} [Fintype A] [DecidableEq A] [Field R]

theorem factor (σ : Perm A) (x : R) (hx : x ≠ 0) :
    (1 : Matrix A A R) - x • σ.permMatrix R =
      ((-x) • σ.permMatrix R) * (1 - x⁻¹ • (σ⁻¹).permMatrix R) := by
  rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  rw [show (-x) * x⁻¹ = -1 by simp [hx], neg_one_smul]
  simp [sub_eq_add_neg, neg_smul, add_comm]

theorem determinant_factor (σ : Perm A) (x : R) (hx : x ≠ 0) :
    ((1 : Matrix A A R) - x • σ.permMatrix R).det =
      (-x)^Fintype.card A * (Perm.sign σ : R) *
      ((1 : Matrix A A R) - x⁻¹ • (σ⁻¹).permMatrix R).det := by
  rw [factor σ x hx, Matrix.det_mul, Matrix.det_smul, Matrix.det_permutation]

end TensorExponent
