import TreeTypes
import GreedyFormula

open Finset Equiv
open scoped BigOperators

namespace TensorExponent

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in

theorem tree_budget {s : ℕ} (f : (Fin s → V) → ℕ) :
    ∑ c ∈ treeComponents (occurrenceIncidence f),
      Fintype.card (CE (occurrenceIncidence f) c) ≤ ∑ x, f x := by
  classical
  calc
    _ ≤ ∑ c : Component (occurrenceIncidence f), Fintype.card (CE (occurrenceIncidence f) c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = Fintype.card (Occurrence f) := component_edge_total _
    _ = _ := occurrence_card f

omit [DecidableEq V] in

theorem tree_count_total {s : ℕ} (f : (Fin s → V) → ℕ) :
    (treeComponents (occurrenceIncidence f)).card =
      ∑ i ∈ range ((∑ x, f x)+1), (treesOfCost f i).card := by
  classical
  let S := treeComponents (occurrenceIncidence f)
  let cost := fun c : Component (occurrenceIncidence f) => Fintype.card (CE (occurrenceIncidence f) c)
  have hb (c : Component (occurrenceIncidence f)) (hc : c∈S) : cost c < (∑ x, f x)+1 := by
    have hh := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hc
    have ht := tree_budget f
    dsimp [S,cost] at hh ⊢
    omega
  calc
    _ = ∑ c ∈ S, (1 : ℕ) := by simp [S]
    _ = ∑ i ∈ range ((∑ x, f x)+1), ∑ c ∈ S.filter (fun c => cost c=i), (1 : ℕ) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to (g := cost)
      intro c hc
      exact Finset.mem_range.mpr (hb c hc)
    _ = _ := by simp [S,cost,treesOfCost]

end TensorExponent

namespace TensorExponent

open Finset Equiv

variable {V : Type*} [Fintype V]

theorem tree_cost_total {s : ℕ} (f : (Fin s → V) → ℕ) :
    (∑ i ∈ range ((∑ x, f x)+1), i*(treesOfCost f i).card) ≤ ∑ x, f x := by
  classical
  let S := treeComponents (occurrenceIncidence f)
  let cost := fun c : Component (occurrenceIncidence f) => Fintype.card (CE (occurrenceIncidence f) c)
  have hb (c : Component (occurrenceIncidence f)) (hc : c∈S) : cost c < (∑ x, f x)+1 := by
    have hh := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hc
    have ht := tree_budget f
    dsimp [S,cost] at hh ⊢
    omega
  calc
    _ = ∑ i ∈ range ((∑ x, f x)+1), ∑ c ∈ S.filter (fun c => cost c=i), cost c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (treesOfCost f i) = S.filter (fun c => cost c=i) from rfl]
      rw [Nat.mul_comm, ← Finset.sum_const_nat]
      intro c hc
      exact (Finset.mem_filter.mp hc).2
    _ = ∑ c ∈ S, cost c := Finset.sum_fiberwise_of_maps_to (g := cost) (fun c hc => Finset.mem_range.mpr (hb c hc)) _
    _ ≤ _ := tree_budget f

end TensorExponent

namespace TensorExponent

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem admissible_vertices_bound {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s) (ho : Odd s)
    (f : (Fin s → V) → ℕ)
    (hf : ∀ σ : Perm V, (∀ x, f (fun i => σ (x i))=f x) → Perm.sign σ=1) :
    Fintype.card V ≤ maximum (treeCount s) s (∑ x, f x) := by
  classical
  let k := ∑ x, f x
  let a := fun i => (treesOfCost f i).card
  have hcost := tree_cost_total f
  change (∑ i ∈ range (k+1), i*a i)≤k at hcost
  rw [Finset.sum_range_succ'] at hcost
  simp only [zero_mul,add_zero] at hcost

  have hgreedy := greedy_counts_bound (treeCount s) a k (treesOfCost_bound hs ho f hf) hcost
  have hzero : a 0≤1 := by
    have h := treesOfCost_bound hs ho f hf 0
    rw [treeCount_zero] at h
    exact h
  have hc := tree_count_total f
  change (treeComponents (occurrenceIncidence f)).card = ∑ i ∈ range (k+1), a i at hc
  rw [Finset.sum_range_succ'] at hc
  have hv := component_global_bound (occurrenceIncidence f) (by simpa using hs)
  rw [Fintype.card_fin, occurrence_card] at hv
  change Fintype.card V≤(s-1)*k+(treeComponents (occurrenceIncidence f)).card at hv
  change Fintype.card V ≤ maximum (treeCount s) s k
  unfold maximum
  omega

end TensorExponent
