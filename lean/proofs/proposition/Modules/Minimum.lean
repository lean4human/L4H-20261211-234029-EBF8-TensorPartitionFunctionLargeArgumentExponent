import PartialStar
import TreeLowerBound

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

theorem higher_rank_minimum (n s : ℕ) (hn : 2≤n) (hs : 2≤s) (ho : Odd s) :
    let k := ((range n).filter (fun k => maximum (treeCount s) s k < n)).card
    (∀ f : (Fin s → Fin n) → ℕ, (∀ σ : Perm (Fin n),
      (∀ x, f (fun i => σ (x i))=f x) → Perm.sign σ=1) → k≤∑ x, f x) ∧
    (∃ f : (Fin s → Fin n) → ℕ, (∀ σ : Perm (Fin n),
      (∀ x, f (fun i => σ (x i))=f x) → Perm.sign σ=1) ∧ (∑ x, f x)=k) := by
  classical
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only
  let k := ((range n).filter (fun k => maximum (treeCount s) s k < n)).card
  obtain ⟨hmin,hmax⟩ := correction_is_minimum (T := treeCount s) hs hn
  change ∀ r<k, maximum (treeCount s) s r<n at hmin
  change n≤maximum (treeCount s) s k at hmax
  constructor
  · intro f hf
    by_contra h
    have hv := admissible_vertices_bound (by omega : 1≤s) ho f hf
    rw [Fintype.card_fin] at hv
    exact (not_lt_of_ge hv) (hmin _ (by omega))
  · by_cases h : (s-1)*k<n
    · let c := n-(s-1)*k
      have hpos : 0<c := by omega
      have hle : c≤greedyCount (treeCount s) k := by
        change n≤maximum (treeCount s) s k at hmax
        unfold maximum at hmax
        have hg : 1≤greedyCount (treeCount s) k := by unfold greedyCount; omega
        dsimp [c]
        omega
      exact selected_forest_realization s k c n (by omega) ho hpos hle (by omega)
    · have hk : 0<k := by
        by_contra hh
        have hz : k=0 := by omega
        have hzero : maximum (treeCount s) s 0=1 := by simp [maximum,greedyCount]
        rw [hz,hzero] at hmax
        omega
      have hp := hmin (k-1) (by omega)
      have hbase : 1+(s-1)*(k-1)≤maximum (treeCount s) s (k-1) := by unfold maximum; omega
      have hl : 1+(s-1)*(k-1)<n := hbase.trans_lt hp
      let q := n-((s-1)*(k-1)+1)
      have hq : q<s-1 := by
        have he : (s-1)*k = (s-1)*(k-1)+(s-1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1≤k by omega), Nat.mul_add,Nat.mul_one]
        omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
      change q<r at hq
      have hqeq : n=r*(k-1)+q+1 := by
        dsimp [q]
        change 1+r*(k-1)<n at hl
        omega
      obtain ⟨f,hf,hf'⟩ := partial_star_realization r (k-1) q n hq ho hqeq
      exact ⟨f,hf,hf'.trans (Nat.sub_add_cancel hk)⟩

end TensorExponent
