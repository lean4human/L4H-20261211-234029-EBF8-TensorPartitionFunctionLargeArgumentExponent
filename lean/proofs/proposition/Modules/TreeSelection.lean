import StarTree
import GreedyFormula
import Mathlib.Data.Finset.Card

open Finset Equiv
open scoped BigOperators

namespace TensorExponent

noncomputable instance (s k : ℕ) : Fintype (TreeClasses s k) := Fintype.ofFinite _

abbrev AvailableTrees (s k : ℕ) := Σ e : Fin (k+1), TreeClasses s e.val

noncomputable instance (s k : ℕ) : Fintype (AvailableTrees s k) := by
  exact Fintype.ofFinite _

theorem exists_tree_selection (s k c : ℕ) (hc : c≤greedyCount (treeCount s) k) :
    ∃ S : Finset (AvailableTrees s k), S.card=c ∧
      (∑ t ∈ S, t.1.val)≤k := by
  classical
  let a (i : ℕ) := if i=0 then 1 else min (treeCount s i) ((k-cheaper (treeCount s) (i-1))/i)
  have ha (i : ℕ) : a i ≤ treeCount s i := by
    unfold a
    split
    · rename_i h
      subst i
      simp [treeCount_zero]
    · exact min_le_left _ _
  have hsets (i : Fin (k+1)) : ∃ S : Finset (TreeClasses s i.val), S.card=a i.val := by
    have hh := ha i.val
    have he : Fintype.card (TreeClasses s i.val) = treeCount s i.val := by rw [treeCount,Nat.card_eq_fintype_card]
    rw [← he] at hh
    obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (TreeClasses s i.val))) (by simpa using hh)
    exact ⟨S,hS⟩
  choose S hS using hsets
  let U : Finset (AvailableTrees s k) := Finset.univ.sigma S
  have hcard : U.card=greedyCount (treeCount s) k := by
    dsimp [U]
    rw [Finset.card_sigma]
    simp_rw [hS]
    rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ']
    simp [greedyCount,a,add_comm]
  have hbudget : (∑ t ∈ U, t.1.val) ≤ k := by
    unfold U
    rw [Finset.sum_sigma]
    simp_rw [Finset.sum_const_nat, hS]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => a j*j),Finset.sum_range_succ']
    simpa [a, Nat.mul_comm] using greedy_budget (treeCount s) k
  obtain ⟨S',hsub,hc'⟩ := Finset.exists_subset_card_eq (hc.trans_eq hcard.symm)
  exact ⟨S',hc', (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans hbudget⟩

end TensorExponent

namespace TensorExponent

theorem selection_exact_cost (s k c : ℕ) (hs : 1≤s) (hc : 0<c)
    (hle : c≤greedyCount (treeCount s) k) :
    ∃ S : Finset (AvailableTrees s k), S.card=c ∧
      (∑ t ∈ S, t.1.val)=k := by
  classical
  obtain ⟨S,hS,hbudget⟩ := exists_tree_selection s k c hle
  if h : (∑ t ∈ S, t.1.val)=k then
    exact ⟨S,hS,h⟩
  else
    have hnon : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hc)
    obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image S (fun t => t.1.val) hnon
    let r := t.1.val + (k - ∑ u ∈ S, u.1.val)
    have hr : r≤k := by
      have hsmall := Finset.single_le_sum (f := fun t : AvailableTrees s k => t.1.val) (fun _ _ => Nat.zero_le _) ht
      dsimp [r]
      omega
    let j : Fin (k+1) := ⟨r,by omega⟩
    let u : AvailableTrees s k := ⟨j,Classical.choice (treeClass_nonempty s j.val hs)⟩
    have hnew : u∉S := by
      intro hu
      have h' := hmax u hu
      change r ≤ t.1.val at h'
      dsimp [r] at h'
      omega
    refine ⟨insert u (S.erase t), ?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun hu => hnew (Finset.mem_of_mem_erase hu)), Finset.card_erase_of_mem ht,hS]
      omega
    · rw [Finset.sum_insert (fun hu => hnew (Finset.mem_of_mem_erase hu))]
      have hsum := Finset.sum_erase_add S (fun t : AvailableTrees s k => t.1.val) ht
      change r + (∑ x ∈ S.erase t, x.1.val)=k
      dsimp [r]
      omega

end TensorExponent
