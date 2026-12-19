import CycleWeights
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

variable {A C : Type*}

noncomputable def label_equiv (σ : Perm A) (label : A → C)
    (hs : Function.Surjective label) (hf : ∀ a, label (σ a)=label a)
    (hc : ∀ a b, label a=label b → σ.SameCycle a b) (B : Type*) :
    (C → B) ≃ {f : A → B // ∀ a, f (σ a)=f a} := by
  classical
  let pre : C → A := fun c => Classical.choose (hs c)
  have hp (c : C) : label (pre c)=c := Classical.choose_spec (hs c)
  refine
    { toFun := fun w => ⟨w ∘ label, fun a => congrArg w (hf a)⟩
      invFun := fun f c => f.val (pre c)
      left_inv := ?_
      right_inv := ?_ }
  · intro w
    funext c
    exact congrArg w (hp c)
  · intro f
    apply Subtype.ext
    funext a
    exact (fixed_iff_sameCycle σ f.val).mp f.property _ _ (hc _ _ (hp (label a)))

variable [Fintype A] [Fintype C] [DecidableEq C]

theorem total_by_labels (label : A → C) (w : C → ℕ) :
    (∑ a : A, w (label a)) = ∑ c : C, (Fintype.card {a // label a=c}) * w c := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := label) (f := fun a => w (label a))
    (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ a : {a // label a=c}, w (label a.val) := by
      apply Finset.sum_subtype
      intro a
      simp
    _ = _ := by simp [fun a : {a // label a=c} => a.property]

end TensorExponent

namespace TensorExponent

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

noncomputable def fixedDegreeEquiv (σ : Perm A) (label : A → C)
    (hs : Function.Surjective label) (hf : ∀ a, label (σ a)=label a)
    (hc : ∀ a b, label a=label b → σ.SameCycle a b) (k d : ℕ) :
    {w : C → Fin (k+1) // (∑ c : C, Fintype.card {a // label a=c} * (w c).val)=d}
      ≃ {f : A → Fin (k+1) // (∀ a, f (σ a)=f a) ∧ (∑ a : A, (f a).val)=d} := by
  classical
  let e := label_equiv σ label hs hf hc (Fin (k+1))
  have he (w : C → Fin (k+1)) : (∑ a : A, ((e w).val a).val) =
      ∑ c : C, Fintype.card {a // label a=c} * (w c).val :=
    total_by_labels label (fun c => (w c).val)
  refine
    { toFun := fun w => ⟨(e w.val).val, (e w.val).property, (he w.val).trans w.property⟩
      invFun := fun f => ⟨e.symm ⟨f.val,f.property.1⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← he, e.apply_symm_apply]
    exact f.property.2
  · intro w
    apply Subtype.ext
    exact e.symm_apply_apply w.val
  · intro f
    apply Subtype.ext
    change (e (e.symm ⟨f.val,f.property.1⟩)).val = f.val
    rw [e.apply_symm_apply]

end TensorExponent
