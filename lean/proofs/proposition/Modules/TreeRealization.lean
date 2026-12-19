import IncidenceWeights

open Equiv Finset SimpleGraph
open scoped BigOperators

namespace TensorExponent

noncomputable def representative {s e : ℕ} (t : TreeClasses s e) : Tree s e :=
  Classical.choose t.property

theorem representative_orbit {s e : ℕ} (t : TreeClasses s e) :
    treeOrbit s e (representative t)=t.val :=
  Classical.choose_spec t.property

theorem selected_forest_realization (s k c n : ℕ) (hs : 1≤s) (ho : Odd s) (hc : 0<c)
    (hle : c≤greedyCount (treeCount s) k) (hn : n=(s-1)*k+c) :
    ∃ w : (Fin s → Fin n) → ℕ, (∀ σ : Perm (Fin n),
      (∀ x, w (fun i => σ (x i))=w x) → Perm.sign σ=1) ∧ (∑ x, w x)=k := by
  classical
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨S,hS,hcost⟩ := selection_exact_cost s k c hs hc hle
  let V (t : S) := Fin ((s-1)*t.val.1.val+1)
  let E (t : S) := Fin t.val.1.val
  let f (t : S) : E t → Fin s → V t := (representative t.val.2).val
  have hv : Fintype.card (Σ t : S,V t)=n := by
    rw [Fintype.card_sigma]
    simp only [V,Fintype.card_fin,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
    rw [Finset.sum_coe_sort (f := fun t : AvailableTrees s k => t.1.val), hcost]
    simp [hS,hn]
  have he : Fintype.card (Σ t : S,E t)=k := by
    rw [Fintype.card_sigma]
    simp only [E,Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun t : AvailableTrees s k => t.1.val),hcost]
  have hconn (t : S) : (incidenceGraph (f t)).Connected :=
    connected_of_vertices (f t) (representative t.val.2).property.2
  have ht (t : S) : Fintype.card (V t)+Fintype.card (E t)=
      Fintype.card (E t)*Fintype.card (Fin s)+1 := by
    simp only [V,E,Fintype.card_fin]
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm s]
    have hl := Nat.mul_le_mul_left t.val.1.val hs
    simp at hl
    omega
  have hd (t u : S) : (∃ a : V t ≃ V u, ∃ b : E t ≃ E u,
      ∀ e i, f u (b e) i=a (f t e i)) → t=u := by
    intro h
    obtain ⟨a,b,hab⟩ := h
    have hcost' : t.val.1=u.val.1 := by
      apply Fin.ext
      simpa [E] using Fintype.card_congr b
    -- The selected types are distinct at every fixed cost.
    apply Subtype.ext
    apply Sigma.ext hcost'
    have h' : ∀ (x y : AvailableTrees s k), (∀ (a : Fin ((s-1)*x.1.val+1) ≃ Fin ((s-1)*y.1.val+1)) (b : Fin x.1.val ≃ Fin y.1.val), (∀ e i, (representative y.2).val (b e) i=a ((representative x.2).val e i)) → HEq x.2 y.2) := by
      rintro ⟨x,X⟩ ⟨y,Y⟩ a b hab
      have he : x=y := by
        apply Fin.ext
        simpa using Fintype.card_congr b
      subst y
      apply heq_of_eq
      apply Subtype.ext
      rw [← representative_orbit X, ← representative_orbit Y]
      exact same_orbit_of_equiv _ _ _ _ a b hab
    exact h' t.val u.val a b hab
  obtain ⟨w,hw,hsum⟩ := good_weights_of_even (forestIncidence f)
    (Fintype.equivOfCardEq (β := Fin n) (by simpa using hv))
    (fun a b hab => forest_sigma_even f hconn ht hd (by simpa using ho) a b hab)
  exact ⟨w,hw,hsum.trans he⟩

end TensorExponent
