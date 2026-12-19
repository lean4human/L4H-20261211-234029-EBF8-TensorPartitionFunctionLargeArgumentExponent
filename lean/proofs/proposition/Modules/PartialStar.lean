import PartialTreeParity
import TreeRealization

open Equiv SimpleGraph Finset
open scoped BigOperators

namespace TensorExponent

def partialFull (r k q : ℕ) (e : Fin k) (i : Fin (r+1)) : Fin (r*k+q+1) :=
  ⟨(starIncidence r k e i).val,by have h := (starIncidence r k e i).isLt; omega⟩

def partialLast (r k q : ℕ) (j : Fin (q+1)) : Fin (r*k+q+1) :=
  ⟨if j.val=0 then 0 else r*k+j.val,by split <;> omega⟩

def partialRepeat (r q : ℕ) (i : Fin (r+1)) : Fin (q+1) :=
  if h : i.val≤q then ⟨i.val,by omega⟩ else 0

def partialIncidence (r k q : ℕ) : Fin k ⊕ Unit → Fin (r+1) → Fin (r*k+q+1)
  | Sum.inl e => partialFull r k q e
  | Sum.inr _ => fun i => partialLast r k q (partialRepeat r q i)

theorem partialRepeat_surjective (r q : ℕ) (hq : q≤r) :
    Function.Surjective (partialRepeat r q) := by
  intro j
  refine ⟨⟨j.val,by omega⟩,?_⟩
  have hj : j.val≤q := by omega
  simp [partialRepeat,hj]

theorem partial_full_injective (r k q : ℕ) (e : Fin k) :
    Function.Injective (partialFull r k q e) := by
  intro i j h
  apply star_slots r k e
  apply Fin.ext
  exact congrArg (fun v : Fin (r*k+q+1) => v.val) h

theorem partial_last_not_injective (r k q : ℕ) (hq : q<r) :
    ¬ Function.Injective (partialLast r k q ∘ partialRepeat r q) := by
  intro h
  let i : Fin (r+1) := ⟨q+1,by omega⟩
  have hi : partialRepeat r q i = partialRepeat r q 0 := by
    simp [partialRepeat,i]
  have he := h (congrArg (partialLast r k q) hi)
  have hel := congrArg Fin.val he
  change q+1=0 at hel
  omega

end TensorExponent

namespace TensorExponent

open SimpleGraph Equiv

theorem partial_cover (r k q : ℕ) (v : Fin (r*k+q+1)) :
    (∃ e i, partialFull r k q e i=v) ∨ (∃ j, partialLast r k q j=v) := by
  by_cases hv : v.val=0
  · right
    exact ⟨0,Fin.ext (by simp [partialLast,hv])⟩
  · by_cases h : v.val≤r*k
    · left
      have hr : 0<r := by
        by_contra hn
        have hz : r=0 := by omega
        have hzero : r*k=0 := by simp [hz]
        omega
      have he : (v.val-1)/r<k := by
        apply (Nat.div_lt_iff_lt_mul hr).mpr
        have hcomm : k*r=r*k := Nat.mul_comm _ _
        omega
      let e : Fin k := ⟨(v.val-1)/r,he⟩
      let i : Fin (r+1) := ⟨(v.val-1)%r+1,by have hh := Nat.mod_lt (v.val-1) hr; omega⟩
      refine ⟨e,i,Fin.ext ?_⟩
      have hm := Nat.mod_add_div (v.val-1) r
      simp [partialFull,starIncidence,e,i]
      omega
    · right
      let j : Fin (q+1) := ⟨v.val-r*k,by omega⟩
      refine ⟨j,Fin.ext ?_⟩
      simp [partialLast,j,show v.val-r*k≠0 by omega]
      omega

end TensorExponent

namespace TensorExponent

open SimpleGraph Equiv

theorem partial_star_connected (r k q : ℕ) :
    (orientedGraph partialSrc (partialDst (partialFull r k q) (partialLast r k q))
      (partialDistinct (partialFull r k q) (partialLast r k q))).Connected := by
  let G := orientedGraph partialSrc (partialDst (partialFull r k q) (partialLast r k q))
      (partialDistinct (partialFull r k q) (partialLast r k q))
  let root : PartialNodes (Fin (r*k+q+1)) (Fin k) := Sum.inl ⟨0,by omega⟩
  have hfull (e : Fin k) (i : Fin (r+1)) : G.Adj (Sum.inr (Sum.inl e)) (Sum.inl (partialFull r k q e i)) :=
    ⟨Sum.inl (e,i),Or.inl ⟨rfl,rfl⟩⟩
  have hlast (j : Fin (q+1)) : G.Adj (Sum.inr (Sum.inr ())) (Sum.inl (partialLast r k q j)) :=
    ⟨Sum.inr j,Or.inl ⟨rfl,rfl⟩⟩
  have hf (e : Fin k) : G.Reachable root (Sum.inr (Sum.inl e)) := by
    have h := hfull e 0
    have he : Sum.inl (partialFull r k q e 0)=root := by
      congr 1
    rw [he] at h
    exact h.symm.reachable
  have hg : G.Reachable root (Sum.inr (Sum.inr ())) := by
    have h := hlast 0
    have he : Sum.inl (partialLast r k q 0)=root := by
      congr 1
    rw [he] at h
    exact h.symm.reachable
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨root,?_⟩
  rintro (v|e|u)
  · rcases partial_cover r k q v with ⟨e,i,rfl⟩|⟨j,rfl⟩
    · exact (hf e).trans (hfull e i).reachable
    · exact hg.trans (hlast j).reachable
  · exact hf e
  · cases u
    exact hg

end TensorExponent

namespace TensorExponent

open Equiv

theorem partial_star_even (r k q : ℕ) (hq : q<r) (ho : Odd (r+1))
    (a : Perm (Fin (r*k+q+1))) (b : Perm (Fin k ⊕ Unit))
    (h : ∀ e i, partialIncidence r k q (b e) i=a (partialIncidence r k q e i)) :
    Perm.sign a=1 := by
  have hfix : b (Sum.inr ())=Sum.inr () := by
    cases hb : b (Sum.inr ()) with
    | inl e =>
      exfalso
      apply partial_last_not_injective r k q hq
      intro i j hij
      apply partial_full_injective r k q e
      have hi := h (Sum.inr ()) i
      have hj := h (Sum.inr ()) j
      rw [hb] at hi hj
      exact hi.trans ((congrArg a hij).trans hj.symm)
    | inr u => cases u; rfl
  have hleft (e : Fin k) : ∃ d : Fin k, b (Sum.inl e)=Sum.inl d := by
    cases hb : b (Sum.inl e) with
    | inl d => exact ⟨d,rfl⟩
    | inr u =>
      cases u
      have he := b.injective (hb.trans hfix.symm)
      contradiction
  let p (e : Fin k) : Fin k := Classical.choose (hleft e)
  have hp e : b (Sum.inl e)=Sum.inl (p e) := Classical.choose_spec (hleft e)
  have hbij : Function.Bijective p := by
    constructor
    · intro x y he
      have hh : b (Sum.inl x)=b (Sum.inl y) := by rw [hp,hp,he]
      exact Sum.inl.inj (b.injective hh)
    · intro e
      obtain ⟨x,hx⟩ := b.surjective (Sum.inl e)
      cases x with
      | inl d =>
        rw [hp] at hx
        exact ⟨d,Sum.inl.inj hx⟩
      | inr u =>
        cases u
        rw [hfix] at hx
        contradiction
  let b' : Perm (Fin k) := Equiv.ofBijective p hbij
  have hcard : Fintype.card (PartialNodes (Fin (r*k+q+1)) (Fin k)) = Fintype.card (PartialLinks (Fin k) (Fin (r+1)) (Fin (q+1)))+1 := by
    simp only [PartialNodes,PartialLinks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm k r]
    omega
  apply partialTree_even (partialFull r k q) (partialLast r k q) (partial_star_connected r k q) hcard (by simpa using ho) a b'
  · intro e i
    have hh := h (Sum.inl e) i
    rw [hp] at hh
    exact hh
  · intro j
    obtain ⟨i,rfl⟩ := partialRepeat_surjective r q hq.le j
    have hh := h (Sum.inr ()) i
    rw [hfix] at hh
    exact hh

end TensorExponent

namespace TensorExponent

open Equiv Finset

theorem partial_star_realization (r k q n : ℕ) (hq : q<r) (ho : Odd (r+1))
    (hn : n=r*k+q+1) :
    ∃ w : (Fin (r+1) → Fin n) → ℕ, (∀ σ : Perm (Fin n),
      (∀ x, w (fun i => σ (x i))=w x) → Perm.sign σ=1) ∧ (∑ x, w x)=k+1 := by
  obtain ⟨w,hw,hs⟩ := good_weights_of_even (partialIncidence r k q)
    (finCongr hn.symm) (partial_star_even r k q hq ho)
  refine ⟨w,hw,?_⟩
  simpa using hs

end TensorExponent
