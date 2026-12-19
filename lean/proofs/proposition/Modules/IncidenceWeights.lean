import Occurrences
import ForestConstruction

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

variable {V E I : Type*} [Fintype E] [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

noncomputable def incidenceWeights (f : E → I → V) (x : I → V) : ℕ :=
  Nat.card {e // f e=x}

theorem incidence_weights_sum (f : E → I → V) :
    ∑ x, incidenceWeights f x = Fintype.card E := by
  classical
  unfold incidenceWeights
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [Fintype V] [DecidableEq I] in

theorem incidence_weight_lift (f : E → I → V) (a : Perm V)
    (ha : ∀ x, incidenceWeights f (fun i => a (x i))=incidenceWeights f x) :
    ∃ b : Perm E, ∀ e i, f (b e) i=a (f e i) := by
  classical
  let p : Perm (I → V) := Equiv.piCongrRight (fun _ => a)
  let t (x : I → V) : {e // f e=x} ≃ {e // f e=p x} :=
    Fintype.equivOfCardEq (by
      have h := ha x
      unfold incidenceWeights at h
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
      exact h.symm)
  let b := (Equiv.sigmaFiberEquiv f).permCongr (Equiv.sigmaCongr p t)
  refine ⟨b,?_⟩
  intro e i
  have h := (t (f e) ⟨e,rfl⟩).property
  exact congrFun h i

end TensorExponent

namespace TensorExponent

open Equiv Finset

variable {V E I V' : Type*} [Fintype E] [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq I] [Fintype V'] [DecidableEq V']

theorem good_weights_of_even (f : E → I → V) (a : V ≃ V')
    (heven : ∀ σ : Perm V, ∀ τ : Perm E,
      (∀ e i, f (τ e) i=σ (f e i)) → Perm.sign σ=1) :
    ∃ w : (I → V') → ℕ, (∀ σ : Perm V',
      (∀ x, w (fun i => σ (x i))=w x) → Perm.sign σ=1) ∧ ∑ x, w x=Fintype.card E := by
  classical
  let g : E → I → V' := fun e i => a (f e i)
  refine ⟨incidenceWeights g,?_,incidence_weights_sum g⟩
  intro σ hs
  obtain ⟨τ,hτ⟩ := incidence_weight_lift g σ hs
  let π := a.symm.permCongr σ
  have hπ := heven π τ (fun e i => by
    apply a.injective
    change g (τ e) i=a (a.symm (σ (g e i)))
    rw [a.apply_symm_apply]
    exact hτ e i)
  rw [Perm.sign_permCongr] at hπ
  exact hπ

end TensorExponent
