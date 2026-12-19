import TreeTypes

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

def starIncidence (s k : ℕ) (e : Fin k) (i : Fin (s+1)) : Fin (s*k+1) :=
  if h : i.val=0 then ⟨0,by omega⟩ else ⟨s*e.val+i.val,by
    have hle := Nat.mul_le_mul_left s (Nat.succ_le_of_lt e.isLt)
    rw [Nat.mul_succ] at hle
    omega⟩

theorem star_slots (s k : ℕ) (e : Fin k) : Function.Injective (starIncidence s k e) := by
  intro i j h
  have h' := congrArg Fin.val h
  have hv (i : Fin (s+1)) : (starIncidence s k e i).val = if i.val=0 then 0 else s*e.val+i.val := by
    unfold starIncidence
    split <;> rfl
  rw [hv,hv] at h'
  apply Fin.ext
  split at h' <;> split at h' <;> omega

theorem star_connected (s k : ℕ) :
    ∀ u v : Fin (s*k+1), Relation.ReflTransGen (fun a b =>
      ∃ e i j, starIncidence s k e i=a ∧ starIncidence s k e j=b) u v := by
  have hr (v : Fin (s*k+1)) : Relation.ReflTransGen (fun a b =>
      ∃ e i j, starIncidence s k e i=a ∧ starIncidence s k e j=b) 0 v := by
    by_cases hv : v=0
    · subst v
      exact .refl
    · have hp : 0<v.val := by
        by_contra hn
        apply hv
        apply Fin.ext
        change v.val=0
        omega
      have hs : 0<s := by
        by_contra hn
        have h : s=0 := by omega
        have hh := v.isLt
        have hz : s*k=0 := by simp [h]
        omega
      have hk : (v.val-1)/s<k := by
        apply (Nat.div_lt_iff_lt_mul hs).mpr
        have hcomm : k*s=s*k := Nat.mul_comm _ _
        omega
      let e : Fin k := ⟨(v.val-1)/s,hk⟩
      let i : Fin (s+1) := ⟨(v.val-1)%s+1,by have h := Nat.mod_lt (v.val-1) hs; omega⟩
      refine .single ⟨e,0,i,by simp [starIncidence],?_⟩
      apply Fin.ext
      have hm := Nat.mod_add_div (v.val-1) s
      simp [starIncidence,e,i]
      omega
  intro u v
  have hu := hr u
  have hv := hr v
  have hrev : Relation.ReflTransGen (fun a b =>
      ∃ e i j, starIncidence s k e i=a ∧ starIncidence s k e j=b) u 0 := by
    induction hu with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨e,i,j,hi,hj⟩ := h
      exact (Relation.ReflTransGen.single ⟨e,j,i,hj,hi⟩).trans ih
  exact hrev.trans hv

end TensorExponent

namespace TensorExponent

theorem treeClass_nonempty (s k : ℕ) (hs : 1≤s) : Nonempty (TreeClasses s k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  have he : (r+1-1)*k+1 = r*k+1 := by simp
  let a := finCongr he.symm
  let f : Tree (r+1) k := ⟨fun e i => a (starIncidence r k e i),
    fun e => a.injective.comp (star_slots r k e), by
      simpa using relabel_connected (starIncidence r k) a (Equiv.refl _) (star_connected r k)⟩
  exact ⟨⟨treeOrbit (r+1) k f,⟨f,rfl⟩⟩⟩

end TensorExponent

namespace TensorExponent

theorem treeCount_pos (s k : ℕ) (hs : 1≤s) : 0<treeCount s k := by
  let := treeClass_nonempty s k hs
  unfold treeCount
  exact Nat.card_pos

end TensorExponent
