import TreeSelection
import IncidenceIso

open Equiv SimpleGraph Finset
open scoped BigOperators

namespace TensorExponent

variable {C I : Type*} {V E : C → Type*}

def forestIncidence (f : ∀ c, E c → I → V c) : (Σ c, E c) → I → (Σ c, V c) :=
  fun e i => ⟨e.1,f e.1 e.2 i⟩

def nodeLabel : (Σ c, V c) ⊕ (Σ c, E c) ⊕ ((Σ c, E c) × I) → C
  | Sum.inl v => v.1
  | Sum.inr (Sum.inl e) => e.1
  | Sum.inr (Sum.inr p) => p.1.1

theorem nodeLabel_adj (f : ∀ c, E c → I → V c)
    {a b} (h : (incidenceGraph (forestIncidence f)).Adj a b) :
    nodeLabel a = nodeLabel b := by
  rcases a with v|e|p <;> rcases b with w|d|q <;> simp [incidenceGraph] at h
  all_goals try subst_vars
  all_goals rfl

theorem nodeLabel_reachable (f : ∀ c, E c → I → V c) {a b}
    (h : (incidenceGraph (forestIncidence f)).Reachable a b) :
    nodeLabel a = nodeLabel b := by
  have hr := (incidenceGraph (forestIncidence f)).reachable_iff_reflTransGen _ _ |>.mp h
  clear h

  induction hr with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (nodeLabel_adj f ha)

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}

def embedComponentNodes (c : C) : V c ⊕ E c ⊕ (E c × I) ↪
    (Σ c, V c) ⊕ (Σ c, E c) ⊕ ((Σ c, E c) × I) where
  toFun
    | Sum.inl v => Sum.inl ⟨c,v⟩
    | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl ⟨c,e⟩)
    | Sum.inr (Sum.inr (e,i)) => Sum.inr (Sum.inr (⟨c,e⟩,i))
  inj' := by
    rintro (v|e|⟨e,i⟩) (w|d|⟨d,j⟩) h <;> simp_all

def embedComponent (f : ∀ c, E c → I → V c) (c : C) :
    incidenceGraph (f c) →g incidenceGraph (forestIncidence f) where
  toFun := embedComponentNodes c
  map_rel' := by
    rintro (v|e|⟨e,i⟩) (w|d|⟨d,j⟩) h <;> simp [incidenceGraph] at h
    all_goals subst_vars
    all_goals rfl

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}

theorem same_label_reachable (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected) {a b}
    (h : nodeLabel a = nodeLabel b) :
    (incidenceGraph (forestIncidence f)).Reachable a b := by
  have hex (x : (Σ c,V c) ⊕ (Σ c,E c) ⊕ ((Σ c,E c) × I)) :
      ∃ y : V (nodeLabel x) ⊕ E (nodeLabel x) ⊕ (E (nodeLabel x) × I),
        embedComponentNodes (nodeLabel x) y=x := by
    rcases x with ⟨c,v⟩|⟨c,e⟩|⟨⟨c,e⟩,i⟩
    · exact ⟨Sum.inl v,rfl⟩
    · exact ⟨Sum.inr (Sum.inl e),rfl⟩
    · exact ⟨Sum.inr (Sum.inr (e,i)),rfl⟩
  obtain ⟨x,hx⟩ := hex a
  obtain ⟨y,hy⟩ := hex b
  let y' : V (nodeLabel a) ⊕ E (nodeLabel a) ⊕ (E (nodeLabel a) × I) := h.symm ▸ y
  have hy' : embedComponentNodes (nodeLabel a) y'=b := by
    have H (c d : C) (he : c=d) (z : V d ⊕ E d ⊕ (E d × I)) :
        embedComponentNodes c (he.symm ▸ z) = embedComponentNodes d z := by
      subst d
      rfl
    exact (H _ _ h y).trans hy
  rw [← hx,← hy']
  exact (hconn (nodeLabel a)).preconnected x y' |>.map (embedComponent f _)

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}

def forestLabel (f : ∀ c, E c → I → V c) : Component (forestIncidence f) → C :=
  Quot.lift nodeLabel (fun _ _ h => nodeLabel_reachable f h)

theorem forestLabel_injective (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected) :
    Function.Injective (forestLabel f) := by
  intro a b
  induction a using ConnectedComponent.ind
  induction b using ConnectedComponent.ind
  intro he
  exact ConnectedComponent.sound (same_label_reachable f hconn he)

theorem forestLabel_surjective (f : ∀ c, E c → I → V c) [∀ c, Nonempty (V c)] :
    Function.Surjective (forestLabel f) := by
  intro c
  obtain ⟨v⟩ := (inferInstance : Nonempty (V c))
  exact ⟨vertexComponent (forestIncidence f) ⟨c,v⟩,rfl⟩

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}

noncomputable def forestVertexEquiv (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected) (p : Component (forestIncidence f)) :
    CV (forestIncidence f) p ≃ V (forestLabel f p) where
  toFun v := by
    have h : v.val.1 = forestLabel f p := congrArg (forestLabel f) v.property
    exact h ▸ v.val.2
  invFun v := ⟨⟨forestLabel f p,v⟩, forestLabel_injective f hconn rfl⟩
  left_inv := by
    rintro ⟨⟨c,v⟩,h⟩
    apply Subtype.ext
    have he : c = forestLabel f p := congrArg (forestLabel f) h
    exact Sigma.ext he.symm (by subst c; rfl)
  right_inv := by intro v; rfl

noncomputable def forestEdgeEquiv (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected) (p : Component (forestIncidence f)) :
    CE (forestIncidence f) p ≃ E (forestLabel f p) where
  toFun e := by
    have h : e.val.1 = forestLabel f p := congrArg (forestLabel f) e.property
    exact h ▸ e.val.2
  invFun e := ⟨⟨forestLabel f p,e⟩, forestLabel_injective f hconn rfl⟩
  left_inv := by
    rintro ⟨⟨c,e⟩,h⟩
    apply Subtype.ext
    have he : c = forestLabel f p := congrArg (forestLabel f) h
    exact Sigma.ext he.symm (by subst c; rfl)
  right_inv := by intro e; rfl

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}

theorem forest_equiv_incidence (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected) (p : Component (forestIncidence f))
    (e : CE (forestIncidence f) p) (i : I) :
    forestVertexEquiv f hconn p (restrictIncidence (forestIncidence f) p e i) =
      f (forestLabel f p) (forestEdgeEquiv f hconn p e) i := by
  obtain ⟨⟨c,x⟩,hx⟩ := e
  have he : c=forestLabel f p := congrArg (forestLabel f) hx
  subst c
  rfl

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {C I : Type*} {V E : C → Type*}
variable [Fintype C] [Fintype I] [∀ c, Fintype (V c)] [∀ c, Fintype (E c)]

theorem forest_sigma_even [DecidableEq C] [DecidableEq I]
    [∀ c, DecidableEq (V c)] [∀ c, DecidableEq (E c)]
    (f : ∀ c, E c → I → V c)
    (hconn : ∀ c, (incidenceGraph (f c)).Connected)
    (htree : ∀ c, Fintype.card (V c)+Fintype.card (E c)=Fintype.card (E c)*Fintype.card I+1)
    (hdistinct : ∀ c d, (∃ a : V c ≃ V d, ∃ b : E c ≃ E d, ∀ e i, f d (b e) i=a (f c e i)) → c=d)
    (ho : Odd (Fintype.card I)) (a : Perm (Σ c,V c)) (b : Perm (Σ c,E c))
    (h : ∀ e i, forestIncidence f (b e) i=a (forestIncidence f e i)) :
    Perm.sign a=1 := by
  classical
  apply forest_even (forestIncidence f) ho _ _ a b h
  · intro p
    rw [treeComponents,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    rw [Fintype.card_congr (forestVertexEquiv f hconn p),
      Fintype.card_congr (forestEdgeEquiv f hconn p)]
    exact htree _
  · intro p q h'
    obtain ⟨av,be,hab⟩ := h'
    apply forestLabel_injective f hconn
    apply hdistinct
    let ap := forestVertexEquiv f hconn p
    let aq := forestVertexEquiv f hconn q
    let bp := forestEdgeEquiv f hconn p
    let bq := forestEdgeEquiv f hconn q
    refine ⟨(ap.symm.trans av).trans aq,(bp.symm.trans be).trans bq,?_⟩
    intro e i
    change f (forestLabel f q) (bq (be (bp.symm e))) i =
      aq (av (ap.symm (f (forestLabel f p) e i)))
    rw [← forest_equiv_incidence f hconn q, hab]
    have H := forest_equiv_incidence f hconn p (bp.symm e) i
    change ap (restrictIncidence _ p (bp.symm e) i)=f _ (bp (bp.symm e)) i at H
    rw [bp.apply_symm_apply] at H
    rw [← H,ap.symm_apply_apply]

end TensorExponent
