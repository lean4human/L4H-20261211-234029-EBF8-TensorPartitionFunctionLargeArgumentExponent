import AugmentedIncidence
import TensorSign

open Equiv

namespace TensorExponent

variable {V E I J : Type*}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev PartialNodes (V E : Type*) := V ⊕ (E ⊕ Unit)
abbrev PartialLinks (E I J : Type*) := (E × I) ⊕ J

def partialSrc : PartialLinks E I J → PartialNodes V E
  | Sum.inl e => Sum.inr (Sum.inl e.1)
  | Sum.inr _ => Sum.inr (Sum.inr ())

def partialDst (f : E → I → V) (g : J → V) : PartialLinks E I J → PartialNodes V E
  | Sum.inl e => Sum.inl (f e.1 e.2)
  | Sum.inr j => Sum.inl (g j)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem partialDistinct (f : E → I → V) (g : J → V) :
    ∀ e : PartialLinks E I J, partialSrc e ≠ partialDst f g e := by
  intro e
  cases e <;> simp [partialSrc,partialDst]

theorem partialTree_even (f : E → I → V) (g : J → V)
    (hconn : (orientedGraph partialSrc (partialDst f g) (partialDistinct f g)).Connected)
    (hcard : Fintype.card (PartialNodes V E) = Fintype.card (PartialLinks E I J)+1)
    (hodd : Odd (Fintype.card I))
    (a : Perm V) (b : Perm E)
    (hf : ∀ e i, f (b e) i = a (f e i)) (hg : ∀ j, g j = a (g j)) :
    Perm.sign a = 1 := by
  let nodePerm : Perm (PartialNodes V E) := Equiv.sumCongr a (Equiv.sumCongr b (Equiv.refl Unit))
  let linkPerm : Perm (PartialLinks E I J) := Equiv.sumCongr (Equiv.prodCongr b (Equiv.refl I)) (Equiv.refl J)
  have hsrc : ∀ e, partialSrc (linkPerm e) = nodePerm (partialSrc e) := by
    intro e
    cases e <;> rfl
  have hdst : ∀ e, partialDst f g (linkPerm e) = nodePerm (partialDst f g e) := by
    intro e
    cases e with
    | inl e => exact congrArg Sum.inl (hf e.1 e.2)
    | inr j => exact congrArg Sum.inl (hg j)
  have hh := oriented_sign_eq partialSrc (partialDst f g) (partialDistinct f g)
    hconn hcard nodePerm linkPerm hsrc hdst
  have hp : Perm.sign (Equiv.prodCongr b (Equiv.refl I)) = Perm.sign b := by
    rw [sign_prod,Perm.sign_refl,one_pow,mul_one]
    rcases Int.units_eq_one_or (Perm.sign b) with h|h <;> simp [h,hodd.neg_one_pow]
  unfold nodePerm linkPerm at hh
  rw [Perm.sign_sumCongr,Perm.sign_sumCongr,Perm.sign_sumCongr,hp,Perm.sign_refl,Perm.sign_refl,mul_one] at hh
  exact mul_right_cancel (hh.trans (one_mul _).symm)

end TensorExponent
