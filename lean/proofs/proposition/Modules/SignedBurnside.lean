import SignedStabilizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Classical
open MulAction

namespace TensorExponent

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

noncomputable def weightAt (χ : G →* ℤ) (x : X) : ℤ := by
  classical
  exact ∑ g : G, if g • x = x then χ g else 0

theorem weightAt_eq (χ : G →* ℤ) (hχ : ∀ g, χ g = 1 ∨ χ g = -1) (x : X) :
    weightAt χ x = if ∀ g : G, g • x = x → χ g=1 then (Nat.card (stabilizer G x) : ℤ) else 0 := by
  classical
  let H := stabilizer G x
  let : Fintype H := Fintype.ofFinite H
  have h : weightAt χ x = ∑ h : H, χ h.val := by
    unfold weightAt
    rw [← Finset.sum_filter]
    apply Finset.sum_subtype
    intro g
    change g ∈ Finset.univ.filter (fun g => g • x = x) ↔ g • x = x
    simp
  rw [h]
  have hs := signed_sum (G := H) (χ.comp H.subtype) (fun g => hχ g.val)
  rw [Nat.card_eq_fintype_card]
  have he : (∀ g : H, (χ.comp H.subtype) g = 1) ↔ ∀ g : G, g • x = x → χ g = 1 := by
    constructor
    · intro h' g hg
      exact h' ⟨g,hg⟩
    · intro h' g
      exact h' g.val g.property
  change (∑ g : H, (χ.comp H.subtype) g) = if ∀ g : G, g • x = x → χ g = 1 then (Fintype.card H : ℤ) else 0
  by_cases hgood : ∀ g : G, g • x = x → χ g = 1
  · have hgood' := he.mpr hgood
    rw [ite_eq_left hgood, ite_eq_left hgood'] at *
    exact_mod_cast hs
  · have hbad : ¬ ∀ g : H, (χ.comp H.subtype) g = 1 := fun hg => hgood (he.mp hg)
    rw [ite_eq_right hgood, ite_eq_right hbad] at *
    exact_mod_cast hs

theorem weightAt_nonneg (χ : G →* ℤ) (hχ : ∀ g, χ g = 1 ∨ χ g = -1) (x : X) :
    0 ≤ weightAt χ x := by
  rw [weightAt_eq χ hχ]
  split <;> omega

theorem weightAt_pos (χ : G →* ℤ) (hχ : ∀ g, χ g=1 ∨ χ g= -1) (x : X) :
    0 < weightAt χ x ↔ ∀ g : G, g • x=x → χ g=1 := by
  rw [weightAt_eq χ hχ]
  by_cases h : ∀ g : G, g • x=x → χ g=1
  · rw [ite_eq_left h]
    have hp : 0 < Nat.card (stabilizer G x) := Nat.card_pos
    exact iff_of_true (by omega) h
  · rw [ite_eq_right h]
    simp [h]

variable [Fintype X]

theorem signedBurnside_eq (χ : G →* ℤ) : (∑ g : G, χ g * (Finset.univ.filter (fun x : X => g • x=x)).card) = ∑ x : X, weightAt χ x := by
    unfold weightAt
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.sum_filter]
    simp [mul_comm]

theorem signedBurnside_nonneg (χ : G →* ℤ) (hχ : ∀ g, χ g = 1 ∨ χ g = -1) :
    0 ≤ ∑ g : G, χ g * (Finset.univ.filter (fun x : X => g • x = x)).card := by
  rw [signedBurnside_eq]
  exact Finset.sum_nonneg fun x _ => weightAt_nonneg χ hχ x

theorem signedBurnside_pos (χ : G →* ℤ) (hχ : ∀ g, χ g=1 ∨ χ g= -1) :
    (0 < ∑ g : G, χ g * (Finset.univ.filter (fun x : X => g • x = x)).card) ↔
        ∃ x : X, ∀ g : G, g • x=x → χ g=1 := by
  rw [signedBurnside_eq, Finset.sum_pos_iff_of_nonneg (fun x _ => weightAt_nonneg χ hχ x)]
  simp only [Finset.mem_univ, true_and, weightAt_pos χ hχ]

end TensorExponent
