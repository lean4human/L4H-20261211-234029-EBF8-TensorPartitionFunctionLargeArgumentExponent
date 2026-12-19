import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign

open Equiv
open scoped BigOperators

namespace TensorExponent

variable {A : Type*} [Fintype A]

abbrev Occurrence (f : A → ℕ) := Σ a, Fin (f a)

theorem occurrence_card (f : A → ℕ) :
    Fintype.card (Occurrence f) = ∑ a, f a := by
  simp [Occurrence, Fintype.card_sigma]

noncomputable def occurrencePerm (f : A → ℕ) (σ : Perm A) (h : ∀ a, f (σ a)=f a) :
    Perm (Occurrence f) :=
  Equiv.sigmaCongr σ (fun a => finCongr (h a).symm)

omit [Fintype A] in

theorem occurrencePerm_fst (f : A → ℕ) (σ : Perm A) (h : ∀ a, f (σ a)=f a)
    (e : Occurrence f) : (occurrencePerm f σ h e).1 = σ e.1 := rfl

end TensorExponent

namespace TensorExponent

open Equiv

variable {A : Type*}

theorem occurrence_weight_preserved (f : A → ℕ) (σ : Perm A)
    (τ : Perm (Occurrence f)) (h : ∀ e, (τ e).1=σ e.1) :
    ∀ a, f (σ a)=f a := by
  intro a
  let fib (b : A) := {e : Occurrence f // e.1=b}
  have hcard (b : A) : Nat.card (fib b)=f b := by
    let e : fib b ≃ Fin (f b) :=
      { toFun := fun x => finCongr (congrArg f x.property) x.val.2
        invFun := fun i => ⟨⟨b,i⟩,rfl⟩
        left_inv := by rintro ⟨⟨x,i⟩,hx⟩; cases hx; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  let e : fib a ≃ fib (σ a) :=
    { toFun := fun x => ⟨τ x.val, (h x.val).trans (congrArg σ x.property)⟩
      invFun := fun x => ⟨τ.symm x.val, σ.injective (by rw [← h,τ.apply_symm_apply,x.property])⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply _) }
  rw [← hcard, ← hcard a]
  exact (Nat.card_congr e).symm

end TensorExponent
