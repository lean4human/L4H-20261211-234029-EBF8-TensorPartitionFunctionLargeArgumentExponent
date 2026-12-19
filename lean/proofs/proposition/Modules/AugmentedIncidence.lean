import Mathlib.GroupTheory.Perm.Option

import TreeParity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators
open Matrix Equiv

namespace TensorExponent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def augmented (src dst : E → V) : Matrix V (Option E) ℚ :=
  fun v c => match c with
    | none => 1
    | some e => (if dst e=v then 1 else 0) - (if src e=v then 1 else 0)

def orientedGraph (src dst : E → V) (h : ∀ e, src e ≠ dst e) : SimpleGraph V where
  Adj v w := ∃ e, (src e=v ∧ dst e=w) ∨ (src e=w ∧ dst e=v)
  symm := ⟨by rintro v w ⟨e,h'⟩; exact ⟨e,h'.symm⟩⟩
  loopless := ⟨by rintro v ⟨e,h'|h'⟩ <;> exact h e (h'.1.trans h'.2.symm)⟩

omit [Fintype E] [DecidableEq E] in

theorem augmented_kernel_zero (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hconn : (orientedGraph src dst hne).Connected)
    (u : V → ℚ) (hz : u ᵥ* augmented src dst = 0) : u=0 := by
  classical
  have hall (c : Option E) := congrFun hz c
  have he (e : E) : u (src e)=u (dst e) := by
    have hh := hall (some e)
    simp [Matrix.vecMul_apply_eq_sum, augmented, mul_sub, Finset.sum_sub_distrib] at hh
    exact sub_eq_zero.mp hh |>.symm
  obtain ⟨root⟩ := hconn.nonempty
  have hroot (v : V) : u root = u v := by
    have hr := (orientedGraph src dst hne).reachable_iff_reflTransGen root v |>.mp (hconn.preconnected root v)
    induction hr with
    | refl => rfl
    | tail _ ha ih =>
      rcases ha with ⟨e,h'|h'⟩
      · exact ih.trans (by rw [← h'.1, ← h'.2]; exact he e)
      · exact ih.trans (by rw [← h'.1, ← h'.2]; exact (he e).symm)
  have hsum := hall none
  simp [Matrix.vecMul_apply_eq_sum, augmented, ← hroot] at hsum
  let : Nonempty V := ⟨root⟩
  have hcard : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hzroot : u root = 0 := by
    simpa [hcard] using hsum
  funext v
  simpa [← hroot] using hzroot

omit [Fintype E] [DecidableEq E] in

theorem augmented_det_ne_zero (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hconn : (orientedGraph src dst hne).Connected) (e : V ≃ Option E) :
    ((augmented src dst).submatrix id e).det ≠ 0 := by
  classical
  let B := (augmented src dst).submatrix id e
  have hinj : Function.Injective B.vecMul := by
    intro u v huv
    change u ᵥ* B = v ᵥ* B at huv
    have hzero : (u-v) ᵥ* B = 0 := by rw [Matrix.sub_vecMul, huv, sub_self]
    have hfull : (u-v) ᵥ* augmented src dst = 0 := by
      ext c
      have hc := congrFun hzero (e.symm c)
      simpa [B, Matrix.vecMul_apply_eq_sum, Matrix.submatrix_apply] using hc
    exact sub_eq_zero.mp (augmented_kernel_zero src dst hne hconn _ hfull)
  exact ((isUnit_iff_isUnit_det B).mp (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero

theorem oriented_sign_eq (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hconn : (orientedGraph src dst hne).Connected)
    (hcard : Fintype.card V = Fintype.card E+1)
    (a : Perm V) (b : Perm E)
    (hs : ∀ e, src (b e)=a (src e)) (hd : ∀ e, dst (b e)=a (dst e)) :
    Perm.sign a = Perm.sign b := by
  rw [← Equiv.optionCongr_sign b]
  classical
  let e : V ≃ Option E := Fintype.equivOfCardEq (by simpa using hcard)
  apply sign_eq_of_nonsingular_equivariant (augmented src dst) e a (Equiv.optionCongr b)
    (augmented_det_ne_zero src dst hne hconn e)
  intro v c
  cases c with
  | none => rfl
  | some j =>
    change (if dst (b j)=a v then (1:ℚ) else 0) - (if src (b j)=a v then 1 else 0) =
      (if dst j=v then 1 else 0) - (if src j=v then 1 else 0)
    rw [hs,hd]
    simp

end TensorExponent
