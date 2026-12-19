import Components
import IncidenceParity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

open Equiv SimpleGraph

namespace TensorExponent

variable {V E I V' E' : Type*}

def incidenceIso (f : E → I → V) (g : E' → I → V')
    (a : V ≃ V') (b : E ≃ E') (h : ∀ e i, g (b e) i=a (f e i)) :
    incidenceGraph f ≃g incidenceGraph g where
  toEquiv := Equiv.sumCongr a (Equiv.sumCongr b (Equiv.prodCongr b (Equiv.refl I)))
  map_rel_iff' := by
    rintro (v|e|⟨e,i⟩) (w|d|⟨d,j⟩)
    all_goals try rfl
    · change g (b d) j=a v ↔ f d j=v
      rw [h,a.apply_eq_iff_eq]
    · exact b.apply_eq_iff_eq
    · change g (b e) i=a w ↔ f e i=w
      rw [h,a.apply_eq_iff_eq]
    · exact b.apply_eq_iff_eq

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {V E I V' E' : Type*}

theorem iso_vertex_component (f : E → I → V) (g : E' → I → V')
    (a : V ≃ V') (b : E ≃ E') (h : ∀ e i, g (b e) i=a (f e i)) (v : V) :
    (incidenceIso f g a b h).connectedComponentEquiv (vertexComponent f v) =
      vertexComponent g (a v) := rfl

theorem iso_edge_component (f : E → I → V) (g : E' → I → V')
    (a : V ≃ V') (b : E ≃ E') (h : ∀ e i, g (b e) i=a (f e i)) (e : E) :
    (incidenceIso f g a b h).connectedComponentEquiv (edgeComponent f e) =
      edgeComponent g (b e) := rfl

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph

variable {V E I V' E' : Type*}

def restrictIso {C D : Type*} (l : V → C) (m : V' → D)
    (a : V ≃ V') (p : C ≃ D) (h : ∀ v, p (l v)=m (a v)) (c : C) :
    {v // l v=c} ≃ {v // m v=p c} :=
  { toFun := fun v => ⟨a v.val,(h v.val).symm.trans (congrArg p v.property)⟩
    invFun := fun v => ⟨a.symm v.val,p.injective (by rw [h,a.apply_symm_apply,v.property])⟩
    left_inv := fun v => Subtype.ext (a.symm_apply_apply _)
    right_inv := fun v => Subtype.ext (a.apply_symm_apply _) }

theorem restricted_iso_incidence (f : E → I → V) (g : E' → I → V')
    (a : V ≃ V') (b : E ≃ E') (h : ∀ e i, g (b e) i=a (f e i))
    (c : Component f) :
    let p := (incidenceIso f g a b h).connectedComponentEquiv
    ∃ av : CV f c ≃ CV g (p c), ∃ be : CE f c ≃ CE g (p c),
      ∀ e i, restrictIncidence g (p c) (be e) i=av (restrictIncidence f c e i) := by
  dsimp only
  let p := (incidenceIso f g a b h).connectedComponentEquiv
  refine ⟨restrictIso (vertexComponent f) (vertexComponent g) a p (iso_vertex_component f g a b h) c,
    restrictIso (edgeComponent f) (edgeComponent g) b p (iso_edge_component f g a b h) c,?_⟩
  intro e i
  apply Subtype.ext
  exact h e.val i

end TensorExponent

namespace TensorExponent

open Equiv SimpleGraph
open scoped BigOperators

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E] [DecidableEq I]

theorem forest_even (f : E → I → V) (hodd : Odd (Fintype.card I))
    (htree : ∀ c : Component f, c∈treeComponents f)
    (hdistinct : ∀ c d : Component f,
      (∃ a : CV f c ≃ CV f d, ∃ b : CE f c ≃ CE f d,
        ∀ e i, restrictIncidence f d (b e) i=a (restrictIncidence f c e i)) → c=d)
    (a : Perm V) (b : Perm E) (hf : ∀ e i, f (b e) i=a (f e i)) :
    Perm.sign a=1 := by
  classical
  let p := (incidenceIso f f a b hf).connectedComponentEquiv
  have hp (c : Component f) : p c=c := (hdistinct c (p c) (restricted_iso_incidence f f a b hf c)).symm
  have hav (v : V) : vertexComponent f (a v)=vertexComponent f v := (iso_vertex_component f f a b hf v).symm.trans (hp _)
  have hbe (e : E) : edgeComponent f (b e)=edgeComponent f e := (iso_edge_component f f a b hf e).symm.trans (hp _)
  let ac (c : Component f) := a.subtypePerm (p := fun v => vertexComponent f v=c) (fun v => by rw [hav])
  let bc (c : Component f) := b.subtypePerm (p := fun e => edgeComponent f e=c) (fun e => by rw [hbe])
  have hsign (c : Component f) : Perm.sign (ac c)=1 := by
    have hcard : Fintype.card (CV f c) + Fintype.card (CE f c) = Fintype.card (CE f c)*Fintype.card I+1 :=
      (Finset.mem_filter.mp (htree c)).2
    exact fullTree_even (restrictIncidence f c) (restricted_connected f c) hcard hodd (ac c) (bc c)
      (fun e i => Subtype.ext (hf e.val i))
  let l := Fintype.equivFin (Component f) ∘ vertexComponent f
  have hl : ∀ v, l (a v)=l v := fun v => congrArg (Fintype.equivFin (Component f)) (hav v)
  have hb : (a.permMatrix ℤ).BlockTriangular l := by
    intro i j hij
    have hn : a i ≠ j := fun h => (ne_of_lt hij) (by rw [← h,hl])
    simp [PEquiv.toMatrix_apply,hn]
  have H := hb.det
  rw [Matrix.det_permutation] at H
  have hblock (j : Fin (Fintype.card (Component f))) : ((a.permMatrix ℤ).submatrix
      (fun v : {v // l v=j} => v.val) (fun v : {v // l v=j} => v.val)).det = 1 := by
    let c := (Fintype.equivFin (Component f)).symm j
    let e : {v // l v=j} ≃ CV f c := Equiv.subtypeEquivRight fun v => by
      change (Fintype.equivFin (Component f)) (vertexComponent f v)=j ↔ vertexComponent f v=c
      exact (Equiv.eq_symm_apply _).symm
    let q := e.symm.permCongr (ac c)
    have hq : (q.permMatrix ℤ) = (a.permMatrix ℤ).submatrix
        (fun v : {v // l v=j} => v.val) (fun v : {v // l v=j} => v.val) := by
      ext v w
      simp [PEquiv.toMatrix_apply, q, Equiv.permCongr, e, ac, Subtype.ext_iff]
    rw [← hq, Matrix.det_permutation, Perm.sign_permCongr, hsign]
    norm_num
  simp [Matrix.toSquareBlock,Matrix.toSquareBlockProp,Matrix.toBlock,hblock] at H
  exact H

end TensorExponent
