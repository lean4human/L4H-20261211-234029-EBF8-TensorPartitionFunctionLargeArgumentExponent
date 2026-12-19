import Components

open SimpleGraph

namespace TensorExponent

variable {V E I : Type*}

theorem tree_slots_injective (f : E → I → V) (ht : (incidenceGraph f).IsTree) (e : E) :
    Function.Injective (f e) := by
  intro i j h
  let v : V ⊕ E ⊕ (E × I) := Sum.inl (f e i)
  let w : V ⊕ E ⊕ (E × I) := Sum.inr (Sum.inl e)
  let p : (incidenceGraph f).Walk v w :=
    .cons (v := Sum.inr (Sum.inr (e,i))) rfl (.cons (show (incidenceGraph f).Adj (Sum.inr (Sum.inr (e,i))) w from rfl) .nil)
  let q : (incidenceGraph f).Walk v w :=
    .cons (v := Sum.inr (Sum.inr (e,j))) h.symm (.cons (show (incidenceGraph f).Adj (Sum.inr (Sum.inr (e,j))) w from rfl) .nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    change ([v,Sum.inr (Sum.inr (e,i)),w] : List (V ⊕ E ⊕ (E × I))).Nodup
    simp [v,w]
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    change ([v,Sum.inr (Sum.inr (e,j)),w] : List (V ⊕ E ⊕ (E × I))).Nodup
    simp [v,w]
  have hs := ht.isAcyclic.subsingleton_path v w
  have he : (⟨p,hp⟩ : (incidenceGraph f).Path v w) = ⟨q,hq⟩ := hs.elim _ _
  have hw := congrArg (fun z : (incidenceGraph f).Path v w => z.val.support) he
  change [v,Sum.inr (Sum.inr (e,i)),w] = [v,Sum.inr (Sum.inr (e,j)),w] at hw
  simpa using hw

end TensorExponent

namespace TensorExponent

open SimpleGraph

variable {V E I : Type*} [Nonempty I]

theorem vertex_connected_of_incidence (f : E → I → V) (h : (incidenceGraph f).Connected) :
    ∀ u v : V, Relation.ReflTransGen (fun a b : V =>
      ∃ e i j, f e i=a ∧ f e j=b) u v := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let repr : V ⊕ E ⊕ (E × I) → V := fun
    | Sum.inl v => v
    | Sum.inr (Sum.inl e) => f e i₀
    | Sum.inr (Sum.inr (e,i)) => f e i
  let R : V → V → Prop := fun a b => ∃ e i j, f e i=a ∧ f e j=b
  have hadj (a b : V ⊕ E ⊕ (E × I)) (ha : (incidenceGraph f).Adj a b) :
      Relation.ReflTransGen R (repr a) (repr b) := by
    rcases a with v|e|⟨e,i⟩ <;> rcases b with w|d|⟨d,j⟩ <;>
      simp [incidenceGraph] at ha
    · subst v
      exact Relation.ReflTransGen.refl
    · subst e
      exact Relation.ReflTransGen.single ⟨d,i₀,j,rfl,rfl⟩
    · subst w
      exact Relation.ReflTransGen.refl
    · subst d
      exact Relation.ReflTransGen.single ⟨e,i,i₀,rfl,rfl⟩
  intro u v
  have hr := (incidenceGraph f).reachable_iff_reflTransGen _ _ |>.mp (h.preconnected (Sum.inl u) (Sum.inl v))
  have H : ∀ a b, Relation.ReflTransGen (incidenceGraph f).Adj a b →
      Relation.ReflTransGen R (repr a) (repr b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h' ih => exact ih.trans (hadj _ _ h')
  exact H _ _ hr

end TensorExponent

namespace TensorExponent

open SimpleGraph

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] [Nonempty I]

theorem tree_component_properties (f : E → I → V) (c : Component f)
    (hc : c ∈ treeComponents f) :
    (∀ e, Function.Injective (restrictIncidence f c e)) ∧
    (∀ u v : CV f c, Relation.ReflTransGen (fun a b =>
      ∃ e i j, restrictIncidence f c e i=a ∧ restrictIncidence f c e j=b) u v) := by
  classical
  have he : Fintype.card (CV f c) + Fintype.card (CE f c) =
      Fintype.card (CE f c)*Fintype.card I+1 := (Finset.mem_filter.mp hc).2
  have ht := equality_tree (restrictIncidence f c) (restricted_connected f c) he
  exact ⟨tree_slots_injective _ ht, vertex_connected_of_incidence _ ht.connected⟩

end TensorExponent
