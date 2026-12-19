import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace TensorExponent

variable {E I V : Type*}

/-- Subdividing each incidence link by its slot keeps repeated slots distinct. -/
def incidenceGraph (f : E → I → V) : SimpleGraph (V ⊕ E ⊕ (E × I)) where
  Adj a b := match a, b with
    | .inl v, .inr (.inr p) | .inr (.inr p), .inl v => f p.1 p.2 = v
    | .inr (.inl e), .inr (.inr p) | .inr (.inr p), .inr (.inl e) => p.1 = e
    | _, _ => False
  symm := ⟨by rintro (v|e|p) (w|d|q) <;> exact id⟩
  loopless := ⟨by rintro (v|e|p) <;> exact id⟩

def edgeLabel (f : E → I → V) (p : E × I) (b : Bool) :
    (incidenceGraph f).edgeSet :=
  if b then ⟨s(Sum.inl (f p.1 p.2), Sum.inr (Sum.inr p)), rfl⟩
  else ⟨s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p)), rfl⟩

theorem edgeLabel_injective (f : E → I → V) :
    Function.Injective (fun p : (E × I) × Bool => edgeLabel f p.1 p.2) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  have h' := congrArg Subtype.val h
  cases b <;> cases c <;> simp [edgeLabel] at h' ⊢ <;> tauto

theorem edgeLabel_surjective (f : E → I → V) :
    Function.Surjective (fun p : (E × I) × Bool => edgeLabel f p.1 p.2) := by
  rintro ⟨w,hw⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective w
  change (incidenceGraph f).Adj a b at hw
  rcases a with v|e|p <;> rcases b with u|d|q <;> simp [incidenceGraph] at hw
  · subst v
    exact ⟨(q,true),rfl⟩
  · subst e
    exact ⟨(q,false),rfl⟩
  · subst u
    refine ⟨(p,true),?_⟩
    apply Subtype.ext
    exact Sym2.eq_swap
  · subst d
    refine ⟨(p,false),?_⟩
    apply Subtype.ext
    exact Sym2.eq_swap

noncomputable def edgeEquiv (f : E → I → V) :
    ((E × I) × Bool) ≃ (incidenceGraph f).edgeSet :=
  Equiv.ofBijective _ ⟨edgeLabel_injective f, edgeLabel_surjective f⟩

theorem connected_bound [Fintype E] [Fintype I] [Fintype V]
    (f : E → I → V) (h : (incidenceGraph f).Connected) :
    Fintype.card V + Fintype.card E ≤ Fintype.card E * Fintype.card I + 1 := by
  have he := Nat.card_congr (edgeEquiv f)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at he
  have hb := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, ← he] at hb
  omega

theorem equality_tree [Fintype E] [Fintype I] [Fintype V]
    (f : E → I → V) (h : (incidenceGraph f).Connected)
    (heq : Fintype.card V + Fintype.card E = Fintype.card E * Fintype.card I + 1) :
    (incidenceGraph f).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨h,?_⟩
  have he := Nat.card_congr (edgeEquiv f)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at he
  rw [← he, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  omega

theorem reachable_incident (f : E → I → V) (e : E) (i : I) :
    (incidenceGraph f).Reachable (Sum.inl (f e i)) (Sum.inr (Sum.inl e)) := by
  have h1 : (incidenceGraph f).Adj (Sum.inl (f e i)) (Sum.inr (Sum.inr (e,i))) := rfl
  have h2 : (incidenceGraph f).Adj (Sum.inr (Sum.inr (e,i))) (Sum.inr (Sum.inl e)) := rfl
  exact h1.reachable.trans h2.reachable

theorem connected_of_vertices [Nonempty V] [Nonempty I] (f : E → I → V)
    (h : ∀ u v : V, Relation.ReflTransGen (fun a b : V =>
        ∃ e i j, f e i = a ∧ f e j = b) u v) :
    (incidenceGraph f).Connected := by
  classical
  let root : V := Classical.choice inferInstance
  have hv (v : V) : (incidenceGraph f).Reachable (Sum.inl root) (Sum.inl v) := by
    induction h root v with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ ha ih =>
      obtain ⟨e,i,j,rfl,rfl⟩ := ha
      exact ih.trans ((reachable_incident f e i).trans (reachable_incident f e j).symm)
  apply (incidenceGraph f).connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl root,?_⟩
  rintro (v|e|p)
  · exact hv v
  · let i : I := Classical.choice inferInstance
    exact (hv (f e i)).trans (reachable_incident f e i)
  · have he : (incidenceGraph f).Adj (Sum.inl (f p.1 p.2)) (Sum.inr (Sum.inr p)) := rfl
    exact (hv (f p.1 p.2)).trans he.reachable

end TensorExponent
