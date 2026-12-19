import CycleDet
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.EquivFin

open Equiv Matrix
open scoped BigOperators

namespace TensorExponent

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

def restrictCycle (σ : Perm A) {C : Type*} (label : A → C) (h : ∀ a, label (σ a)=label a) (c : C) :
    Perm {a // label a=c} :=
  σ.subtypePerm (fun a => by rw [h])

theorem det_cycle_blocks (σ : Perm A) (x : R) {C : Type*} [Fintype C] [LinearOrder C]
    (label : A → C) (hlabel : Function.Surjective label) (h : ∀ a, label (σ a)=label a) :
    (cycleMatrix σ x).det = ∏ c : C, (cycleMatrix (restrictCycle σ label h c) x).det := by
  classical
  have hb : (cycleMatrix σ x).BlockTriangular label := by
    intro i j hij
    have hn : i ≠ j := fun he => (ne_of_lt hij) (congrArg label he.symm)
    have hs : i ≠ σ j := fun he => (ne_of_lt hij) ((congrArg label he).trans (h j) |>.symm)
    simp [cycleMatrix, hn, hs]
  rw [hb.det, Finset.image_univ_of_surjective hlabel]
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  ext i j
  change (if (i : A) = (j : A) then 1 else 0) - x * (if (i : A) = σ j then 1 else 0) = _
  simp [cycleMatrix, restrictCycle, Subtype.ext_iff]

theorem det_of_transitive_cycle (σ : Perm A) (x : R) [Nonempty A]
    (hcycle : ∀ a b, σ.SameCycle a b) :
    (cycleMatrix σ x).det = 1-x^Fintype.card A := by
  classical
  by_cases hfix : ∃ a, σ a=a
  · obtain ⟨a,ha⟩ := hfix
    have hsub : Subsingleton A := ⟨fun b c => ((hcycle a b).eq_of_left ha).symm.trans ((hcycle a c).eq_of_left ha)⟩
    let : Subsingleton A := hsub
    have hcard : Fintype.card A=1 := Fintype.card_eq_one_iff.mpr ⟨a,fun b => Subsingleton.elim _ _⟩
    let : Unique A := ⟨⟨a⟩, fun b => Subsingleton.elim b a⟩
    rw [hcard, pow_one, Matrix.det_unique]
    unfold cycleMatrix
    rw [ite_eq_left rfl, ite_eq_left (Subsingleton.elim _ _), mul_one]
  · push Not at hfix
    have hσ : σ.IsCycle := by
      obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a,hfix a,fun b _ => hcycle a b⟩
    exact cycle_det σ x hfix hcycle hσ

theorem cycle_factorization (σ : Perm A) (x : R) {C : Type*} [Fintype C] [LinearOrder C]
    (label : A → C) (hlabel : Function.Surjective label) (h : ∀ a, label (σ a)=label a)
    (hcycle : ∀ a b, label a=label b → σ.SameCycle a b) :
    (cycleMatrix σ x).det = ∏ c : C, (1-x^Fintype.card {a // label a=c}) := by
  classical
  rw [det_cycle_blocks σ x label hlabel h]
  apply Finset.prod_congr rfl
  intro c _
  have hn : Nonempty {a // label a=c} := by
    obtain ⟨a,ha⟩ := hlabel c
    exact ⟨⟨a,ha⟩⟩
  apply det_of_transitive_cycle
  intro a b
  apply (Perm.sameCycle_subtypePerm).mpr
  exact hcycle a b (a.property.trans b.property.symm)

omit [DecidableEq A] in

theorem exists_cycle_labels (σ : Perm A) :
    ∃ k : ℕ, ∃ label : A → Fin k,
      Function.Surjective label ∧ (∀ a, label (σ a)=label a) ∧
      ∀ a b, label a=label b ↔ σ.SameCycle a b := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid σ)
  let : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let label : A → Fin (Fintype.card Q) := fun a => e (Quotient.mk _ a)
  refine ⟨_,label,?_,?_,?_⟩
  · intro c
    obtain ⟨a,ha⟩ := Quotient.exists_rep (e.symm c)
    exact ⟨a,by simp [label,ha]⟩
  · intro a
    apply congrArg e
    apply Quotient.sound
    exact ⟨-1,by simp⟩
  · intro a b
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)

end TensorExponent
