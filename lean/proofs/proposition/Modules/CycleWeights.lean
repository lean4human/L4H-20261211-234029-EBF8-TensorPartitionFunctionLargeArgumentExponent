import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Card

open Equiv

namespace TensorExponent

variable {A B : Type*}

theorem fixed_iff_sameCycle (σ : Perm A) (f : A → B) :
    (∀ a, f (σ a)=f a) ↔ ∀ a b, σ.SameCycle a b → f a=f b := by
  constructor
  · intro h a b hab
    obtain ⟨k,rfl⟩ := hab
    have hpow (n : ℕ) (a : A) : f ((σ^n) a) = f a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]
    cases k with
    | ofNat n => exact (hpow n a).symm
    | negSucc n =>
      have hh := hpow (n+1) ((σ^(Int.negSucc n)) a)
      have he : (σ^(n+1)) ((σ^(Int.negSucc n)) a) = a := by
        rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add]
        have hz : (↑(n + 1) : ℤ) + Int.negSucc n = 0 := by omega
        rw [hz, zpow_zero]
        rfl
      rw [he] at hh
      exact hh
  · intro h a
    exact (h a (σ a) ⟨1,by simp⟩).symm

noncomputable def cycleWeight (σ : Perm A) (f : A → B) (h : ∀ a, f (σ a)=f a) :
    Quotient (Perm.SameCycle.setoid σ) → B :=
  Quotient.lift f (fun a b h' => (fixed_iff_sameCycle σ f).mp h a b h')

theorem cycleWeight_apply (σ : Perm A) (f : A → B) (h : ∀ a, f (σ a)=f a) (a : A) :
    cycleWeight σ f h (Quotient.mk _ a) = f a := rfl

end TensorExponent
