import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign

open Equiv Matrix

namespace TensorExponent

variable {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Field R] [CharZero R]

theorem sign_eq_of_nonsingular_equivariant (A : Matrix V W R) (e : V ≃ W)
    (σ : Perm V) (τ : Perm W) (hA : (A.submatrix id e).det ≠ 0)
    (h : ∀ i j, A (σ i) (τ j) = A i j) :
    Perm.sign σ = Perm.sign τ := by
  let B : Matrix V V R := A.submatrix id e
  let τ' : Perm V := e.symm.permCongr τ
  have hB : B.submatrix σ τ' = B := by
    ext i j
    simpa [B, τ', Matrix.submatrix_apply] using h i (e j)
  have hd : (Perm.sign σ : R) * (Perm.sign τ' : R) * B.det = B.det := by
    calc
      _ = (B.submatrix σ τ').det := by
        have heq : B.submatrix σ τ' = (B.submatrix σ id).submatrix id τ' := rfl
        rw [heq, Matrix.det_permute', Matrix.det_permute]
        ac_rfl
      _ = _ := congrArg Matrix.det hB
  have hz : (Perm.sign σ : R) * (Perm.sign τ' : R) = 1 := by
    apply mul_right_cancel₀ hA
    simpa using hd
  rw [Perm.sign_permCongr] at hz
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ|hσ <;>
    rcases Int.units_eq_one_or (Perm.sign τ) with hτ|hτ <;>
    simp [hσ,hτ] at hz ⊢ <;> exact (by norm_cast at hz : False)

end TensorExponent
