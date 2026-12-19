import Incidence
import AugmentedIncidence
import TensorSign

open Equiv

namespace TensorExponent

variable {V E I : Type*}

abbrev Nodes (V E I : Type*) := V ⊕ E ⊕ (E × I)
abbrev Links (E I : Type*) := (E × I) × Bool

def linkSrc (p : Links E I) : Nodes V E I := Sum.inr (Sum.inr p.1)
def linkDst (f : E → I → V) (p : Links E I) : Nodes V E I :=
  if p.2 then Sum.inl (f p.1.1 p.1.2) else Sum.inr (Sum.inl p.1.1)

theorem distinctEndpoints (f : E → I → V) (p : Links E I) :
    linkSrc p ≠ linkDst f p := by
  rcases p with ⟨q,b⟩
  cases b <;> simp [linkSrc,linkDst]

theorem oriented_eq (f : E → I → V) :
    orientedGraph linkSrc (linkDst f) (distinctEndpoints f) = incidenceGraph f := by
  ext a b
  constructor
  · rintro ⟨⟨p,c⟩,h|h⟩
    · rcases h with ⟨rfl,rfl⟩
      cases c <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      cases c <;> rfl
  · rcases a with v|e|p <;> rcases b with w|d|q <;> intro h <;> try contradiction
    · exact ⟨(q,true), Or.inr ⟨rfl, congrArg Sum.inl h⟩⟩
    · exact ⟨(q,false), Or.inr ⟨rfl, congrArg (fun x => Sum.inr (Sum.inl x)) h⟩⟩
    · exact ⟨(p,true), Or.inl ⟨rfl, congrArg Sum.inl h⟩⟩
    · exact ⟨(p,false), Or.inl ⟨rfl, congrArg (fun x => Sum.inr (Sum.inl x)) h⟩⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

theorem fullTree_even (f : E → I → V)
    (hconn : (incidenceGraph f).Connected)
    (hcard : Fintype.card V + Fintype.card E = Fintype.card E * Fintype.card I+1)
    (hodd : Odd (Fintype.card I))
    (a : Perm V) (b : Perm E)
    (hf : ∀ e i, f (b e) i = a (f e i)) :
    Perm.sign a = 1 := by
  let p : Perm (E × I) := Equiv.prodCongr b (Equiv.refl I)
  let nodePerm : Perm (Nodes V E I) := Equiv.sumCongr a (Equiv.sumCongr b p)
  let linkPerm : Perm (Links E I) := Equiv.prodCongr p (Equiv.refl Bool)
  have hsrc : ∀ e, linkSrc (linkPerm e) = nodePerm (linkSrc e) := by intro e; rfl
  have hdst : ∀ e, linkDst f (linkPerm e) = nodePerm (linkDst f e) := by
    rintro ⟨⟨e,i⟩,c⟩
    cases c <;> simp [linkDst,linkPerm,nodePerm,p,hf]
  have hcard' : Fintype.card (Nodes V E I) = Fintype.card (Links E I)+1 := by
    simp only [Nodes, Links, Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  have hh := oriented_sign_eq linkSrc (linkDst f) (distinctEndpoints f)
    (by rwa [oriented_eq]) hcard' nodePerm linkPerm hsrc hdst
  have hp : Perm.sign p = Perm.sign b := by
    unfold p
    rw [sign_prod,Perm.sign_refl,one_pow,mul_one]
    rcases Int.units_eq_one_or (Perm.sign b) with h1|h1 <;> simp [h1,hodd.neg_one_pow]
  have hlink : Perm.sign linkPerm = 1 := block_even p (by decide)
  rw [hlink] at hh
  unfold nodePerm at hh
  rw [Perm.sign_sumCongr,Perm.sign_sumCongr,hp,Int.units_mul_self,mul_one] at hh
  exact hh

end TensorExponent
