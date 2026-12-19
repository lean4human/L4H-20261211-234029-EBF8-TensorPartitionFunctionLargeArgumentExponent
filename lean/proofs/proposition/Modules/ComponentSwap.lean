import TensorSign
import TreeSlots

open Equiv

namespace TensorExponent

variable {A B : Type*}

def exchange (e : A ≃ B) : Perm (A ⊕ B) :=
  (Equiv.sumCongr e e.symm).trans (Equiv.sumComm B A)

@[simp] theorem exchange_inl (e : A ≃ B) (a : A) :
    exchange e (Sum.inl a) = Sum.inr (e a) := rfl

@[simp] theorem exchange_inr (e : A ≃ B) (b : B) :
    exchange e (Sum.inr b) = Sum.inl (e.symm b) := rfl

theorem exchange_sign [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (hodd : Odd (Fintype.card A)) : Perm.sign (exchange e) = -1 := by
  let h : Bool × A ≃ A ⊕ B :=
    { toFun := fun p => if p.1 then Sum.inr (e p.2) else Sum.inl p.2
      invFun := fun p => p.elim (fun a => (false,a)) (fun b => (true,e.symm b))
      left_inv := by rintro ⟨b,a⟩; cases b <;> simp
      right_inv := by rintro (a|b) <;> simp }
  have he : h.permCongr (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl A)) = exchange e := by
    ext a
    rcases a with a|b <;> simp [h, Equiv.permCongr]
  rw [← he, Perm.sign_permCongr]
  exact swap_odd_blocks hodd

end TensorExponent

namespace TensorExponent

open Equiv

variable {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]

abbrev Fiber (label : X → C) (c : C) := {x // label x=c}

noncomputable def fiberSum (label : X → C) {c d : C} (hne : c≠d) :
    Fiber label c ⊕ (Fiber label d ⊕ {x : X // label x≠c ∧ label x≠d}) ≃ X := by
  classical
  refine
    { toFun := fun x => x.elim Subtype.val (fun z => z.elim Subtype.val Subtype.val)
      invFun := fun x => if hc : label x=c then Sum.inl ⟨x,hc⟩
        else if hd : label x=d then Sum.inr (Sum.inl ⟨x,hd⟩)
        else Sum.inr (Sum.inr ⟨x,hc,hd⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro (x|x|x)
    · simp [Sum.elim, x.property]
    · simp [Sum.elim, x.property,hne.symm]
    · simp [Sum.elim, x.property.1,x.property.2]
  · intro x
    by_cases hc : label x=c
    · simp [Sum.elim,hc]
    · by_cases hd : label x=d <;> simp [Sum.elim,hc,hd,hne.symm]

end TensorExponent

namespace TensorExponent

open Equiv

variable {X C : Type*} [DecidableEq C]

noncomputable def exchangeFibers (label : X → C) {c d : C} (hne : c≠d)
    (e : Fiber label c ≃ Fiber label d) : Perm X :=
  let sum := (Equiv.sumAssoc (Fiber label c) (Fiber label d) {x : X // label x≠c ∧ label x≠d}).trans (fiberSum label hne)
  sum.permCongr (Equiv.sumCongr (exchange e) (Equiv.refl _))

theorem exchangeFibers_sign [Fintype X] [DecidableEq X] (label : X → C) {c d : C}
    (hne : c≠d) (e : Fiber label c ≃ Fiber label d) (ho : Odd (Fintype.card (Fiber label c))) :
    Perm.sign (exchangeFibers label hne e) = -1 := by
  classical
  unfold exchangeFibers
  rw [Perm.sign_permCongr, Perm.sign_sumCongr,exchange_sign e ho,Perm.sign_refl,mul_one]

end TensorExponent

namespace TensorExponent

open Equiv

variable {X C : Type*} [DecidableEq C]

theorem exchangeFibers_on_left (label : X → C) {c d : C} (hne : c≠d)
    (e : Fiber label c ≃ Fiber label d) (x : Fiber label c) :
    exchangeFibers label hne e x.val = (e x).val := by
  classical
  let s := (Equiv.sumAssoc (Fiber label c) (Fiber label d) {x : X // label x≠c ∧ label x≠d}).trans (fiberSum label hne)
  have hx : s (Sum.inl (Sum.inl x))=x.val := rfl
  have hy : s (Sum.inl (Sum.inr (e x)))=(e x).val := rfl
  change (s.permCongr _) x.val = _
  rw [← hx]
  change s (Equiv.sumCongr (exchange e) (Equiv.refl _) (s.symm (s (Sum.inl (Sum.inl x))))) = _
  rw [s.symm_apply_apply]
  exact hy

theorem exchangeFibers_on_right (label : X → C) {c d : C} (hne : c≠d)
    (e : Fiber label c ≃ Fiber label d) (x : Fiber label d) :
    exchangeFibers label hne e x.val = (e.symm x).val := by
  classical
  let s := (Equiv.sumAssoc (Fiber label c) (Fiber label d) {x : X // label x≠c ∧ label x≠d}).trans (fiberSum label hne)
  have hx : s (Sum.inl (Sum.inr x))=x.val := rfl
  have hy : s (Sum.inl (Sum.inl (e.symm x)))=(e.symm x).val := rfl
  change (s.permCongr _) x.val = _
  rw [← hx]
  change s (Equiv.sumCongr (exchange e) (Equiv.refl _) (s.symm (s (Sum.inl (Sum.inr x))))) = _
  rw [s.symm_apply_apply]
  exact hy

theorem exchangeFibers_outside (label : X → C) {c d : C} (hne : c≠d)
    (e : Fiber label c ≃ Fiber label d) (x : X) (hc : label x≠c) (hd : label x≠d) :
    exchangeFibers label hne e x = x := by
  classical
  let s := (Equiv.sumAssoc (Fiber label c) (Fiber label d) {x : X // label x≠c ∧ label x≠d}).trans (fiberSum label hne)
  let y : {x : X // label x≠c ∧ label x≠d} := ⟨x,hc,hd⟩
  have hx : s (Sum.inr y)=x := rfl
  change (s.permCongr _) x = _
  rw [← hx]
  change s (Equiv.sumCongr (exchange e) (Equiv.refl _) (s.symm (s (Sum.inr y)))) = _
  rw [s.symm_apply_apply]
  rfl

end TensorExponent

namespace TensorExponent

open Equiv

variable {V E I C : Type*} [DecidableEq C]

theorem exchange_preserves_incidence (f : E → I → V) (vl : V → C) (el : E → C)
    (h : ∀ e i, vl (f e i)=el e)
    {c d : C} (hne : c≠d)
    (a : Fiber vl c ≃ Fiber vl d) (b : Fiber el c ≃ Fiber el d)
    (hab : ∀ (e : Fiber el c) i,
      f (b e).val i = (a ⟨f e.val i,(h e.val i).trans e.property⟩).val) :
    ∀ e i, f (exchangeFibers el hne b e) i = exchangeFibers vl hne a (f e i) := by
  intro e i
  by_cases hc : el e=c
  · let ec : Fiber el c := ⟨e,hc⟩
    have hv : vl (f e i)=c := (h e i).trans hc
    rw [exchangeFibers_on_left el hne b ec, exchangeFibers_on_left vl hne a ⟨f e i,hv⟩]
    exact hab ec i
  · by_cases hd : el e=d
    · let ed : Fiber el d := ⟨e,hd⟩
      have hv : vl (f e i)=d := (h e i).trans hd
      rw [exchangeFibers_on_right el hne b ed, exchangeFibers_on_right vl hne a ⟨f e i,hv⟩]
      have hh := hab (b.symm ed) i
      have hh' : (⟨f (b (b.symm ed)).val i, (h _ i).trans (b (b.symm ed)).property⟩ : Fiber vl d) =
          a ⟨f (b.symm ed).val i,(h _ i).trans (b.symm ed).property⟩ := Subtype.ext hh
      have hk := congrArg (fun v => (a.symm v).val) hh'
      simpa [ed] using hk.symm
    · rw [exchangeFibers_outside el hne b e hc hd, exchangeFibers_outside vl hne a (f e i)
        (by rwa [h]) (by rwa [h])]

end TensorExponent
