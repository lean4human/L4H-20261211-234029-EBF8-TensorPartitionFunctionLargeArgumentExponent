import CycleChoice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Equiv Matrix
open scoped BigOperators

namespace TensorExponent

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

def cycleMatrix (σ : Perm A) (x : R) : Matrix A A R :=
  fun i j => (if i=j then 1 else 0) - x*(if i=σ j then 1 else 0)

theorem cycle_det (σ : Perm A) (x : R) (hne : ∀ a, σ a≠a)
    (hcycle : ∀ a b, σ.SameCycle a b) (hσ : σ.IsCycle) :
    (cycleMatrix σ x).det = 1-x^Fintype.card A := by
  classical
  have hσne : σ ≠ 1 := hσ.ne_one
  rw [Matrix.det_apply']
  let term : Perm A → R := fun τ => (Perm.sign τ : R) * ∏ i, cycleMatrix σ x (τ i) i
  change (∑ τ : Perm A, term τ) = _
  have hzero (τ : Perm A) (ht : τ ∉ ({1,σ} : Finset (Perm A))) : term τ=0 := by
    have hb : ¬ ∀ a, τ a=a ∨ τ a=σ a := by
      intro h
      apply ht
      rcases choice_on_cycle σ τ h hne hcycle with h'|h' <;> simp [h']
    push Not at hb
    obtain ⟨a,ha,hb⟩ := hb
    have hz : cycleMatrix σ x (τ a) a=0 := by simp [cycleMatrix,ha,hb]
    unfold term
    have hp : (∏ i, cycleMatrix σ x (τ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hz
    rw [hp,mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({1,σ} : Finset (Perm A))) (fun τ _ ht => hzero τ ht)]
  rw [Finset.sum_insert (by simpa using hσne.symm), Finset.sum_singleton]
  have h1 : term 1=1 := by
    unfold term
    simp [cycleMatrix,fun a => (hne a).symm]
  have h2 : term σ = (Perm.sign σ : R)*(-x)^Fintype.card A := by
    unfold term
    simp [cycleMatrix,hne]
  rw [h1,h2,hσ.sign]
  have hsup : σ.support = Finset.univ := by
    ext a
    simp [hne]
  rw [hsup,Finset.card_univ]
  rw [show (-x)^Fintype.card A = (-1:R)^Fintype.card A*x^Fintype.card A by rw [← mul_pow]; simp]
  have hc : ((↑((-1 : ℤˣ)^Fintype.card A) : ℤ) : R) = (-1:R)^Fintype.card A := by simp
  simp only [Units.val_neg, Int.cast_neg, hc]
  rw [neg_mul, ← mul_assoc, ← mul_pow]
  simp [sub_eq_add_neg]

end TensorExponent
