import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace TensorExponent

variable {G : Type*} [Group G] [Fintype G]

theorem signed_sum_zero (χ : G →* ℤ) (h : ∃ a, χ a = -1) :
    (∑ g : G, χ g) = 0 := by
  obtain ⟨a,ha⟩ := h
  have he : (∑ g : G, χ (a * g)) = ∑ g : G, χ g := by
    exact Equiv.sum_comp (⟨fun g => a*g, fun g => a⁻¹*g, by intro g; simp, by intro g; simp⟩) χ
  simp only [map_mul,ha,neg_one_mul,Finset.sum_neg_distrib] at he
  omega

theorem signed_sum (χ : G →* ℤ) (hχ : ∀ g, χ g = 1 ∨ χ g = -1) :
    (∑ g : G, χ g) = if ∀ g, χ g = 1 then Fintype.card G else 0 := by
  classical
  split
  · rename_i h
    simp [h]
  · rename_i h
    apply signed_sum_zero
    push Not at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,(hχ a).resolve_left ha⟩

end TensorExponent
