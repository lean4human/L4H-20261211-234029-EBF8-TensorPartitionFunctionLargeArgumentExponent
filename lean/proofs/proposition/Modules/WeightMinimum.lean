import WeightAction
import RankOne

open Equiv Finset
open scoped BigOperators

namespace TensorExponent

variable {G A : Type*} [Group G] [Fintype A]

theorem finite_weight_minimum (ρ : G →* Perm A) (χ : G →* ℤ) (k : ℕ)
    (hmin : ∀ f : A → ℕ, (∀ g : G, (∀ a, f (ρ g a)=f a) → χ g=1) → k≤∑ a, f a)
    (hreal : ∃ f : A → ℕ, (∀ g : G, (∀ a, f (ρ g a)=f a) → χ g=1) ∧ (∑ a, f a)=k) :
    (∀ d<k, ¬ ∃ f : DegreeWeights A k d,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1) ∧
    (∃ f : DegreeWeights A k k, ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1) := by
  constructor
  · intro d hd h
    obtain ⟨f,hf⟩ := h
    have hl := hmin (fun a => (f.val a).val) (fun g hg => hf g (fun a => Fin.ext (hg a)))
    exact (not_le_of_gt hd) (hl.trans_eq f.property)
  · obtain ⟨f,hf,hs⟩ := hreal
    have hb (a : A) : f a<k+1 := by
      have hh := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    let fw : DegreeWeights A k k := ⟨fun a => ⟨f a,hb a⟩,hs⟩
    exact ⟨fw, fun g hg => hf g (fun a => congrArg Fin.val (hg a))⟩

end TensorExponent
