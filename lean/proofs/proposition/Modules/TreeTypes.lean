import RepeatedTrees

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

def Tree (s e : ℕ) := {f : Fin e → Fin s → Fin ((s-1)*e+1) //
    (∀ edge, Function.Injective (f edge)) ∧
    ∀ u v, Relation.ReflTransGen (fun a b =>
      ∃ edge i j, f edge i=a ∧ f edge j=b) u v}

def treeOrbit (s e : ℕ) (f : Tree s e) : Set (Fin e → Fin s → Fin ((s-1)*e+1)) :=
  {g | ∃ a : Perm (Fin ((s-1)*e+1)), ∃ b : Perm (Fin e),
    ∀ edge i, g (b edge) i=a (f.val edge i)}

abbrev TreeClasses (s e : ℕ) := Set.range (treeOrbit s e)

noncomputable def treeCount (s e : ℕ) : ℕ := Nat.card (TreeClasses s e)

theorem mem_own_orbit (s e : ℕ) (f : Tree s e) : f.val ∈ treeOrbit s e f := by
  exact ⟨1,1,fun _ _ => rfl⟩

theorem same_orbit_of_equiv (s e : ℕ) (f g : Tree s e)
    (a : Perm (Fin ((s-1)*e+1))) (b : Perm (Fin e))
    (h : ∀ edge i, g.val (b edge) i = a (f.val edge i)) :
    treeOrbit s e f = treeOrbit s e g := by
  ext z
  constructor
  · rintro ⟨a',b',hz⟩
    refine ⟨a'*a⁻¹,b'*b⁻¹,fun edge i => ?_⟩
    change z (b' (b⁻¹ edge)) i = a' (a⁻¹ (g.val edge i))
    have hh := h (b⁻¹ edge) i
    have hb : b (b⁻¹ edge)=edge := b.apply_symm_apply edge
    rw [hb] at hh
    rw [hz,hh]
    exact congrArg a' (a.symm_apply_apply _).symm
  · rintro ⟨a',b',hz⟩
    exact ⟨a'*a,b'*b,fun edge i => by change z (b' (b edge)) i = a' (a (f.val edge i)); rw [hz,h]⟩

end TensorExponent

namespace TensorExponent

open Equiv Finset

theorem orbit_eq_implies_equiv (s e : ℕ) (f g : Tree s e)
    (h : treeOrbit s e f=treeOrbit s e g) :
    ∃ a : Perm (Fin ((s-1)*e+1)), ∃ b : Perm (Fin e),
      ∀ edge i, g.val (b edge) i=a (f.val edge i) := by
  have hm := mem_own_orbit s e g
  rw [← h] at hm
  exact hm

theorem relabel_connected {V E I V' E' : Type*} (f : E → I → V)
    (a : V ≃ V') (b : E ≃ E')
    (h : ∀ u v : V, Relation.ReflTransGen (fun x y =>
      ∃ e i j, f e i=x ∧ f e j=y) u v) :
    ∀ u v : V', Relation.ReflTransGen (fun x y =>
      ∃ e i j, a (f (b.symm e) i)=x ∧ a (f (b.symm e) j)=y) u v := by
  intro u v
  have hr := h (a.symm u) (a.symm v)
  have H : ∀ x y, Relation.ReflTransGen (fun x y : V => ∃ e i j, f e i=x ∧ f e j=y) x y →
      Relation.ReflTransGen (fun x y : V' =>
        ∃ e i j, a (f (b.symm e) i)=x ∧ a (f (b.symm e) j)=y) (a x) (a y) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ h' ih =>
      obtain ⟨e,i,j,hi,hj⟩ := h'
      exact ih.tail ⟨b e,i,j,by simpa using congrArg a hi,by simpa using congrArg a hj⟩
  simpa using H _ _ hr

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def componentTree {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s)
    (f : E → Fin s → V) (c : Component f) (hc : c ∈ treeComponents f) :
    Tree s (Fintype.card (CE f c)) := by
  classical
  let k := Fintype.card (CE f c)
  have he := (Finset.mem_filter.mp hc).2
  rw [Fintype.card_fin] at he
  have hv : Fintype.card (CV f c) = (s-1)*k+1 := by
    dsimp [k]
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm s]
    have hle := Nat.mul_le_mul_left (Fintype.card (CE f c)) hs
    simp only [Nat.mul_one] at hle

    omega
  let a := Fintype.equivOfCardEq (β := Fin ((s-1)*k+1)) (by simpa using hv)
  let b := Fintype.equivFin (CE f c)
  have hp := tree_component_properties f c hc
  refine ⟨fun e i => a (restrictIncidence f c (b.symm e) i), ?_, ?_⟩
  · intro e
    exact a.injective.comp (hp.1 (b.symm e))
  · exact relabel_connected (restrictIncidence f c) a b hp.2

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V E : Type*} [Fintype V] [Fintype E]

theorem componentTree_equiv {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s)
    (f : E → Fin s → V) (c : Component f) (hc : c ∈ treeComponents f) :
    ∃ a : CV f c ≃ Fin ((s-1)*Fintype.card (CE f c)+1),
      ∃ b : CE f c ≃ Fin (Fintype.card (CE f c)),
        ∀ e i, (componentTree hs f c hc).val (b e) i = a (restrictIncidence f c e i) := by
  classical
  unfold componentTree
  dsimp only
  have he := (Finset.mem_filter.mp hc).2
  rw [Fintype.card_fin] at he
  have hv : Fintype.card (CV f c) = Fintype.card (Fin ((s-1)*Fintype.card (CE f c)+1)) := by
    rw [Fintype.card_fin, Nat.sub_mul, Nat.one_mul, Nat.mul_comm s]
    have hle := Nat.mul_le_mul_left (Fintype.card (CE f c)) hs
    simp only [Nat.mul_one] at hle
    omega
  refine ⟨Fintype.equivOfCardEq hv,Fintype.equivFin (CE f c),?_⟩
  intro e i
  rw [Equiv.symm_apply_apply]

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def componentTreeAt {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s)
    (f : E → Fin s → V) (c : Component f) (hc : c ∈ treeComponents f)
    (k : ℕ) (hk : Fintype.card (CE f c)=k) : Tree s k :=
  hk ▸ componentTree hs f c hc

theorem componentTreeAt_equiv {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s)
    (f : E → Fin s → V) (c : Component f) (hc : c ∈ treeComponents f)
    (k : ℕ) (hk : Fintype.card (CE f c)=k) :
    ∃ a : CV f c ≃ Fin ((s-1)*k+1), ∃ b : CE f c ≃ Fin k,
      ∀ e i, (componentTreeAt hs f c hc k hk).val (b e) i = a (restrictIncidence f c e i) := by
  subst k
  exact componentTree_equiv hs f c hc

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem orbit_distinct_components {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s) (ho : Odd s)
    (f : (Fin s → V) → ℕ)
    (hf : ∀ σ : Perm V, (∀ x, f (fun i => σ (x i))=f x) → Perm.sign σ=1)
    (c d : Component (occurrenceIncidence f))
    (hc : c ∈ treeComponents (occurrenceIncidence f)) (hd : d ∈ treeComponents (occurrenceIncidence f))
    (k : ℕ) (hck : Fintype.card (CE (occurrenceIncidence f) c)=k)
    (hdk : Fintype.card (CE (occurrenceIncidence f) d)=k)
    (he : treeOrbit s k (componentTreeAt hs (occurrenceIncidence f) c hc k hck) =
          treeOrbit s k (componentTreeAt hs (occurrenceIncidence f) d hd k hdk)) : c=d := by
  let F := occurrenceIncidence f
  obtain ⟨a,b,hab⟩ := orbit_eq_implies_equiv _ _ _ _ he
  obtain ⟨ac,bc,hc'⟩ := componentTreeAt_equiv hs F c hc k hck
  obtain ⟨ad,bd,hd'⟩ := componentTreeAt_equiv hs F d hd k hdk
  apply admissible_distinct_tree f (by simpa using ho) hf c d hc
    ((ac.trans a).trans ad.symm) ((bc.trans b).trans bd.symm)
  intro e i
  apply ad.injective
  have H := hab (bc e) i
  rw [hc'] at H
  have H' := hd' (bd.symm (b (bc e))) i
  rw [bd.apply_symm_apply] at H'
  change ad (restrictIncidence F d (bd.symm (b (bc e))) i) =
    ad (ad.symm (a (ac (restrictIncidence F c e i))))
  rw [ad.apply_symm_apply, ← H', H]

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def treesOfCost {s : ℕ} (f : (Fin s → V) → ℕ) (k : ℕ) :
    Finset (Component (occurrenceIncidence f)) := by
  classical
  exact (treeComponents (occurrenceIncidence f)).filter (fun c =>
    Fintype.card (CE (occurrenceIncidence f) c)=k)

theorem treesOfCost_bound {s : ℕ} [Nonempty (Fin s)] (hs : 1≤s) (ho : Odd s)
    (f : (Fin s → V) → ℕ)
    (hf : ∀ σ : Perm V, (∀ x, f (fun i => σ (x i))=f x) → Perm.sign σ=1)
    (k : ℕ) : (treesOfCost f k).card≤treeCount s k := by
  classical
  let S := treesOfCost f k
  have hp (c : S) : c.val ∈ treeComponents (occurrenceIncidence f) ∧
    Fintype.card (CE (occurrenceIncidence f) c.val)=k := (Finset.mem_filter.mp c.property)
  let map : S → TreeClasses s k := fun c =>
    ⟨treeOrbit s k (componentTreeAt hs (occurrenceIncidence f) c.val (hp c).1 k (hp c).2),
      ⟨_,rfl⟩⟩
  have hm : Function.Injective map := by
    intro c d he
    apply Subtype.ext
    exact orbit_distinct_components hs ho f hf c.val d.val (hp c).1 (hp d).1 k
      (hp c).2 (hp d).2 (congrArg Subtype.val he)
  have h := Nat.card_le_card_of_injective map hm
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

end TensorExponent

namespace TensorExponent

open Equiv Finset

theorem treeCount_zero (s : ℕ) : treeCount s 0 = 1 := by
  classical
  have h : Nonempty (Tree s 0) := by
    refine ⟨⟨fun e => Fin.elim0 e, ?_,?_⟩⟩
    · intro e
      exact Fin.elim0 e
    · intro u v
      have he : u=v := by apply Fin.ext; omega
      subst v
      exact .refl
  let t := Classical.choice h
  have ht : ∀ q : Tree s 0, q=t := by
    intro q
    apply Subtype.ext
    funext e
    exact Fin.elim0 e
  let e : TreeClasses s 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨treeOrbit s 0 t,⟨t,rfl⟩⟩
      left_inv := by rintro ⟨q,⟨v,rfl⟩⟩; apply Subtype.ext; rw [ht v]
      right_inv := fun _ => rfl }
  rw [treeCount, Nat.card_congr e]
  simp

end TensorExponent
