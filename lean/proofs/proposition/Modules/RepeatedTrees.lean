import ComponentSwap
import Occurrences

open Equiv

namespace TensorExponent

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V]

def occurrenceIncidence (f : (I → V) → ℕ) : Occurrence f → I → V :=
  fun e i => e.1 i

omit [Fintype I] [DecidableEq I] in
theorem repeated_tree_odd (f : (I → V) → ℕ)
    (c d : Component (occurrenceIncidence f)) (hne : c≠d)
    (a : CV (occurrenceIncidence f) c ≃ CV (occurrenceIncidence f) d)
    (b : CE (occurrenceIncidence f) c ≃ CE (occurrenceIncidence f) d)
    (hab : ∀ e i, restrictIncidence (occurrenceIncidence f) d (b e) i =
      a (restrictIncidence (occurrenceIncidence f) c e i))
    (hodd : Odd (Fintype.card (CV (occurrenceIncidence f) c))) :
    ∃ σ : Perm V, Perm.sign σ = -1 ∧ ∀ x : I → V, f (fun i => σ (x i))=f x := by
  classical
  let F := occurrenceIncidence f
  let σ := exchangeFibers (vertexComponent F) hne a
  let τ := exchangeFibers (edgeComponent F) hne b
  have H := exchange_preserves_incidence F (vertexComponent F) (edgeComponent F)
    (incident_same_component F) hne a b (fun e i => congrArg Subtype.val (hab e i))
  have hσ := exchangeFibers_sign (vertexComponent F) hne a (by
    convert hodd using 1
    exact congrArg (fun x : Fintype (CV F c) => @Fintype.card _ x) (Subsingleton.elim _ _))
  refine ⟨σ,hσ,?_⟩
  let π : Perm (I → V) := Equiv.piCongrRight (fun _ => σ)
  apply occurrence_weight_preserved f π τ
  intro e
  funext i
  exact H e i

end TensorExponent

namespace TensorExponent

open Equiv

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V]

theorem admissible_distinct_tree (f : (I → V) → ℕ) (hI : Odd (Fintype.card I))
    (hf : ∀ σ : Perm V, (∀ x : I → V, f (fun i => σ (x i))=f x) → Perm.sign σ=1)
    (c d : Component (occurrenceIncidence f)) (hc : c ∈ treeComponents (occurrenceIncidence f))
    (a : CV (occurrenceIncidence f) c ≃ CV (occurrenceIncidence f) d)
    (b : CE (occurrenceIncidence f) c ≃ CE (occurrenceIncidence f) d)
    (hab : ∀ e i, restrictIncidence (occurrenceIncidence f) d (b e) i =
      a (restrictIncidence (occurrenceIncidence f) c e i)) :
    c=d := by
  classical
  by_contra hne
  have he := (Finset.mem_filter.mp hc).2
  have hodd : Odd (Fintype.card (CV (occurrenceIncidence f) c)) := by
    obtain ⟨j,hj⟩ := hI
    rw [hj, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at he
    exact ⟨Fintype.card (CE (occurrenceIncidence f) c)*j,by omega⟩
  obtain ⟨σ,hs,hm⟩ := repeated_tree_odd f c d hne a b hab hodd
  have hp := hf σ hm
  rw [hs] at hp
  norm_num at hp

end TensorExponent
