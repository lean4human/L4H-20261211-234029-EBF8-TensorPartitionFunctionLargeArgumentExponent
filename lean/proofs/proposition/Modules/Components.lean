import Incidence

open Equiv SimpleGraph
open scoped BigOperators

namespace TensorExponent

variable {V E I : Type*}

abbrev Component (f : E → I → V) := (incidenceGraph f).ConnectedComponent

def vertexComponent (f : E → I → V) (v : V) : Component f :=
  (incidenceGraph f).connectedComponentMk (Sum.inl v)

def edgeComponent (f : E → I → V) (e : E) : Component f :=
  (incidenceGraph f).connectedComponentMk (Sum.inr (Sum.inl e))

theorem incident_same_component (f : E → I → V) (e : E) (i : I) :
    vertexComponent f (f e i) = edgeComponent f e :=
  ConnectedComponent.sound (reachable_incident f e i)

abbrev CV (f : E → I → V) (c : Component f) := {v // vertexComponent f v=c}
abbrev CE (f : E → I → V) (c : Component f) := {e // edgeComponent f e=c}

def restrictIncidence (f : E → I → V) (c : Component f) : CE f c → I → CV f c :=
  fun e i => ⟨f e.val i, (incident_same_component f e.val i).trans e.property⟩

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph
variable {V E I : Type*}

theorem slotComponent_eq (f : E → I → V) (e : E) (i : I) :
    (incidenceGraph f).connectedComponentMk (Sum.inr (Sum.inr (e,i))) = edgeComponent f e :=
  ConnectedComponent.sound (show (incidenceGraph f).Adj (Sum.inr (Sum.inr (e,i))) (Sum.inr (Sum.inl e)) from rfl).reachable

def componentNodes (f : E → I → V) (c : Component f) :
    (CV f c ⊕ CE f c ⊕ (CE f c × I)) ≃ c.supp where
  toFun
    | Sum.inl v => ⟨Sum.inl v.val,v.property⟩
    | Sum.inr (Sum.inl e) => ⟨Sum.inr (Sum.inl e.val),e.property⟩
    | Sum.inr (Sum.inr (e,i)) => ⟨Sum.inr (Sum.inr (e.val,i)),(slotComponent_eq f e.val i).trans e.property⟩
  invFun := fun p => by
    rcases p with ⟨v|e|p,h⟩
    · exact Sum.inl ⟨v,h⟩
    · exact Sum.inr (Sum.inl ⟨e,h⟩)
    · exact Sum.inr (Sum.inr (⟨p.1,(slotComponent_eq f p.1 p.2).symm.trans h⟩,p.2))
  left_inv := by rintro (v|e|⟨e,i⟩) <;> rfl
  right_inv := by rintro ⟨v|e|⟨e,i⟩,h⟩ <;> rfl

def componentIso (f : E → I → V) (c : Component f) :
    incidenceGraph (restrictIncidence f c) ≃g c.toSimpleGraph where
  toEquiv := componentNodes f c
  map_rel_iff' := by
    intro x y
    change (incidenceGraph f).Adj (componentNodes f c x).val (componentNodes f c y).val ↔
      (incidenceGraph (restrictIncidence f c)).Adj x y
    rcases x with v|e|⟨e,i⟩ <;> rcases y with u|d|⟨d,j⟩
    all_goals try rfl
    · change f d.val j=v.val ↔ restrictIncidence f c d j=v
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · exact Subtype.ext_iff.symm
    · change f e.val i=u.val ↔ restrictIncidence f c e i=u
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · exact Subtype.ext_iff.symm

theorem restricted_connected (f : E → I → V) (c : Component f) :
    (incidenceGraph (restrictIncidence f c)).Connected :=
  (componentIso f c).connected_iff.mpr c.connected_toSimpleGraph

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph
open scoped BigOperators

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
variable (f : E → I → V)

noncomputable instance : Fintype (Component f) := Fintype.ofFinite _

noncomputable instance (c : Component f) : Fintype (CV f c) := Fintype.ofFinite _

noncomputable instance (c : Component f) : Fintype (CE f c) := Fintype.ofFinite _

theorem component_vertex_total : (∑ c : Component f, Fintype.card (CV f c))=Fintype.card V := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (vertexComponent f))

theorem component_edge_total : (∑ c : Component f, Fintype.card (CE f c))=Fintype.card E := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (edgeComponent f))

theorem component_bound (c : Component f) :
    Fintype.card (CV f c) + Fintype.card (CE f c) ≤ Fintype.card (CE f c)*Fintype.card I+1 :=
  connected_bound (restrictIncidence f c) (restricted_connected f c)

end TensorExponent

namespace TensorExponent

open Finset
open scoped BigOperators

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

noncomputable def treeComponents (f : E → I → V) : Finset (Component f) := by
  classical
  exact univ.filter (fun c => Fintype.card (CV f c) + Fintype.card (CE f c) =
    Fintype.card (CE f c)*Fintype.card I+1)

theorem component_global_bound (f : E → I → V) (_hI : 1≤Fintype.card I) :
    Fintype.card V ≤ (Fintype.card I-1)*Fintype.card E + (treeComponents f).card := by
  classical
  have hb (c : Component f) : Fintype.card (CV f c) ≤
      (Fintype.card I-1)*Fintype.card (CE f c) + if c ∈ treeComponents f then 1 else 0 := by
    have hh := component_bound f c
    have he : (Fintype.card I-1)*Fintype.card (CE f c) =
        Fintype.card (CE f c)*Fintype.card I - Fintype.card (CE f c) := by
      rw [Nat.sub_mul,one_mul,Nat.mul_comm (Fintype.card I)]
    rw [he]
    by_cases hc : c ∈ treeComponents f
    · rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      have hne : Fintype.card (CV f c) + Fintype.card (CE f c) ≠
          Fintype.card (CE f c)*Fintype.card I+1 := by
        simpa [treeComponents] using hc
      omega
  calc
    _ = ∑ c : Component f, Fintype.card (CV f c) := (component_vertex_total f).symm
    _ ≤ ∑ c : Component f, ((Fintype.card I-1)*Fintype.card (CE f c) + if c ∈ treeComponents f then 1 else 0) :=
      Finset.sum_le_sum fun c _ => hb c
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, component_edge_total]
      simp

end TensorExponent
