import CycleWeights
import Mathlib.GroupTheory.Perm.Sign

open Equiv

namespace TensorExponent

variable {A : Type*} [DecidableEq A]

theorem choice_on_cycle (σ τ : Perm A)
    (h : ∀ a, τ a=a ∨ τ a=σ a)
    (hne : ∀ a, σ a ≠ a)
    (hcycle : ∀ a b, σ.SameCycle a b) : τ=1 ∨ τ=σ := by
  classical
  have hprop : ∀ a, (τ (σ a) = σ a) = (τ a=a) := by
    intro a
    apply propext
    constructor
    · intro hf
      rcases h a with hi|hm
      · exact hi
      · have he := τ.injective (hm.trans hf.symm)
        exact (hne a he.symm).elim
    · intro hf
      by_contra hn
      have hm (a' : A) := (h a').resolve_left
      obtain ⟨b,hb⟩ := τ.surjective (σ a)
      rcases h b with hb'|hb'
      · have he : b=σ a := hb'.symm.trans hb
        exact hn (by simpa [he] using hb')
      · have he : b=a := σ.injective (hb'.symm.trans hb)
        exact (hne a (by simpa [he,hf] using hb.symm)).elim
  have hc := (fixed_iff_sameCycle σ (fun a => τ a=a)).mp hprop
  by_cases hx : ∀ a, τ a=a
  · left
    apply Equiv.ext
    exact hx
  · right
    push Not at hx
    obtain ⟨x,hx⟩ := hx
    apply Equiv.ext
    intro a
    apply (h a).resolve_left
    intro ha
    exact hx (Eq.mpr (hc x a (hcycle x a)) ha)

end TensorExponent
