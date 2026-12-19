import SignedBurnside
import FixedWeights
import Mathlib.GroupTheory.Perm.Sign

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

variable {G A : Type*} [Group G] [Fintype G] [Fintype A]

abbrev DegreeWeights (A : Type*) [Fintype A] (k d : ℕ) :=
  {f : A → Fin (k+1) // (∑ a : A, (f a).val)=d}

noncomputable instance (k d : ℕ) : Fintype (DegreeWeights A k d) := by
  unfold DegreeWeights
  exact Fintype.ofFinite _

@[instance_reducible] def weightAction (ρ : G →* Perm A) (k d : ℕ) : MulAction G (DegreeWeights A k d) where
  smul g f := ⟨fun a => f.val (ρ g⁻¹ a), by
    exact (Equiv.sum_comp (ρ g⁻¹) (fun a => (f.val a).val)).trans f.property⟩
  one_smul f := by
    apply Subtype.ext
    funext a
    change f.val (ρ (1:G)⁻¹ a) = f.val a
    simp
  mul_smul g h f := by
    apply Subtype.ext
    funext a
    change f.val (ρ (g*h)⁻¹ a) = f.val (ρ h⁻¹ (ρ g⁻¹ a))
    rw [mul_inv_rev,map_mul,Perm.mul_apply]

omit [Fintype G] in

theorem weight_fixed_iff (ρ : G →* Perm A) (k d : ℕ) (g : G) (f : DegreeWeights A k d) :
    let := weightAction ρ k d
    g • f=f ↔ ∀ a, f.val (ρ g a)=f.val a := by
  let := weightAction ρ k d
  constructor
  · intro h a
    have hh := congrFun (congrArg Subtype.val h) (ρ g a)
    change f.val (ρ g⁻¹ (ρ g a)) = f.val (ρ g a) at hh
    rw [map_inv] at hh
    change f.val ((ρ g).symm (ρ g a)) = f.val (ρ g a) at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh.symm
  · intro h
    apply Subtype.ext
    funext a
    change f.val (ρ g⁻¹ a)=f.val a
    have hh := h (ρ g⁻¹ a)
    rw [map_inv] at hh
    change f.val (ρ g ((ρ g).symm a)) = f.val ((ρ g).symm a) at hh
    rw [Equiv.apply_symm_apply] at hh
    rw [map_inv]
    exact hh.symm

end TensorExponent

namespace TensorExponent

variable {G A : Type*} [Group G] [Fintype G] [Fintype A]

theorem coefficient_pos (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1) (k d : ℕ) :
    (0 < ∑ g : G, χ g * (Nat.card {f : DegreeWeights A k d // ∀ a, f.val (ρ g a)=f.val a} : ℤ)) ↔
      ∃ f : DegreeWeights A k d, ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1 := by
  classical
  let := weightAction ρ k d
  have hcard (g : G) :
      Nat.card {f : DegreeWeights A k d // ∀ a, f.val (ρ g a)=f.val a} =
        (univ.filter (fun f : DegreeWeights A k d => g • f=f)).card := by
    rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun f => by simpa only [mem_filter, mem_univ, true_and] using (weight_fixed_iff ρ k d g f).symm)
  simp only [hcard]
  have h := @signedBurnside_pos G (DegreeWeights A k d) _ _ (weightAction ρ k d) _ χ hχ
  have h' : (0 < ∑ g : G, χ g * ((univ.filter (fun f : DegreeWeights A k d => g • f=f)).card : ℤ)) ↔
      ∃ f : DegreeWeights A k d, ∀ g : G, g • f=f → χ g=1 := by
    classical
    convert h using 3
    all_goals congr 3; ext; simp
  refine h'.trans ?_
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f, fun g hg => hf g ((weight_fixed_iff ρ k d g f).mpr hg)⟩
  · rintro ⟨f,hf⟩
    exact ⟨f, fun g hg => hf g ((weight_fixed_iff ρ k d g f).mp hg)⟩

end TensorExponent

namespace TensorExponent

variable {G A : Type*} [Group G] [Fintype G] [Fintype A]

theorem coefficient_nonneg (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1) (k d : ℕ) :
    0 ≤ ∑ g : G, χ g * (Nat.card {f : DegreeWeights A k d // ∀ a, f.val (ρ g a)=f.val a} : ℤ) := by
  classical
  let := weightAction ρ k d
  have hcard (g : G) :
      Nat.card {f : DegreeWeights A k d // ∀ a, f.val (ρ g a)=f.val a} =
        (univ.filter (fun f : DegreeWeights A k d => g • f=f)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun f => by simpa only [mem_filter, mem_univ, true_and] using (weight_fixed_iff ρ k d g f).symm)
  simp only [hcard]
  have h := @signedBurnside_nonneg G (DegreeWeights A k d) _ _ (weightAction ρ k d) _ χ hχ
  convert h using 3
  congr 3

end TensorExponent
