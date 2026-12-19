import WeightAction
import TruncationLimit
import LeadingLimit

open Equiv Finset Filter
open scoped BigOperators Topology

namespace TensorExponent

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

theorem fixed_degree_card (σ : Perm A) (label : A → C)
    (hs : Function.Surjective label) (hf : ∀ a, label (σ a)=label a)
    (hc : ∀ a b, label a=label b → σ.SameCycle a b) (k d : ℕ) :
    Nat.card {w : C → Fin (k+1) // (∑ c : C, Fintype.card {a // label a=c} * (w c).val)=d}
      = Nat.card {f : DegreeWeights A k d // ∀ a, f.val (σ a)=f.val a} := by
  let e := fixedDegreeEquiv σ label hs hf hc k d
  apply Nat.card_congr
  exact e.trans {
    toFun := fun f => ⟨⟨f.val,f.property.2⟩,f.property.1⟩
    invFun := fun f => ⟨f.val.val,f.property,f.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end TensorExponent

namespace TensorExponent

open Finset

variable {G A : Type*} [Group G] [Fintype G] [Fintype A]
variable {C : G → Type*} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]

omit [Group G] in

theorem signed_truncation_sum (length : ∀ g, C g → ℕ) (weight : G → ℝ) (k : ℕ) (y : ℝ) :
    (∑ g : G, weight g * truncated (length g) k y) =
      ∑ p : Σ g, C g → Fin (k+1), weight p.1 * y^(∑ c : C p.1, length p.1 c * (p.2 c).val) := by
  unfold truncated
  simp_rw [Finset.mul_sum]
  rw [Fintype.sum_sigma]

end TensorExponent

namespace TensorExponent

open Finset

variable {G : Type*} [Fintype G]
variable {C : G → Type*} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]

theorem coeff_sigma (length : ∀ g, C g → ℕ) (weight : G → ℝ) (k d : ℕ) :
    (∑ p ∈ univ.filter (fun p : Σ g, C g → Fin (k+1) =>
      (∑ c : C p.1, length p.1 c * (p.2 c).val)=d), weight p.1) =
      ∑ g : G, weight g * (Nat.card {w : C g → Fin (k+1) //
        (∑ c : C g, length g c * (w c).val)=d} : ℝ) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end TensorExponent

namespace TensorExponent

open Finset Filter

variable {G : Type*} [Fintype G]
variable {C : G → Type*} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]

theorem signed_product_limit (length : ∀ g, C g → ℕ) (hpos : ∀ g c, 0<length g c)
    (weight : G → ℝ) (k : ℕ)
    (hzero : ∀ d<k, ∑ g : G, weight g * (Nat.card {w : C g → Fin (k+1) //
        (∑ c : C g, length g c * (w c).val)=d} : ℝ)=0) :
    Tendsto (fun x : ℝ => x^k * ∑ g : G, weight g *
      (∏ c : C g, (1-(x⁻¹)^length g c))⁻¹) atTop
      (𝓝 (∑ g : G, weight g * (Nat.card {w : C g → Fin (k+1) //
        (∑ c : C g, length g c * (w c).val)=k} : ℝ))) := by
  classical
  have hlead := leading_limit
    (fun p : Σ g, C g → Fin (k+1) => ∑ c : C p.1, length p.1 c * (p.2 c).val)
    (fun p => weight p.1) k (fun d hd => (coeff_sigma length weight k d).trans (hzero d hd))
  rw [coeff_sigma] at hlead
  have htrunc : Tendsto (fun x : ℝ => x^k * ∑ g : G, weight g * truncated (length g) k x⁻¹) atTop
      (𝓝 (∑ g : G, weight g * (Nat.card {w : C g → Fin (k+1) //
        (∑ c : C g, length g c * (w c).val)=k} : ℝ))) := by
    apply hlead.congr'
    filter_upwards with x
    rw [signed_truncation_sum]
  have he := tendsto_finsetSum (univ : Finset G) (fun g _ =>
    (tendsto_const_nhds (x := weight g)).mul (truncated_error_atTop (length g) (hpos g) k))
  simp only [mul_zero, Finset.sum_const_zero] at he
  have hh := htrunc.add he
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with x
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  ring_nf

end TensorExponent

namespace TensorExponent

open Finset Filter

variable {G A : Type*} [Group G] [Fintype G] [Fintype A]
variable {C : G → Type*} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]

theorem first_signed_coefficient_limit (ρ : G →* Perm A) (χ : G →* ℤ)
    (hχ : ∀ g, χ g=1 ∨ χ g= -1)
    (label : ∀ g, A → C g)
    (hs : ∀ g, Function.Surjective (label g))
    (hf : ∀ g a, label g (ρ g a)=label g a)
    (hc : ∀ g a b, label g a=label g b → (ρ g).SameCycle a b)
    (k : ℕ)
    (hminimal : ∀ d<k, ¬ ∃ f : DegreeWeights A k d,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1)
    (hexists : ∃ f : DegreeWeights A k k,
      ∀ g : G, (∀ a, f.val (ρ g a)=f.val a) → χ g=1) :
    ∃ z : ℝ, 0<z ∧ Tendsto (fun x : ℝ => x^k * ∑ g : G, (χ g : ℝ) *
      (∏ c : C g, (1-(x⁻¹)^Fintype.card {a // label g a=c}))⁻¹) atTop (𝓝 z) := by
  classical
  let length := fun g (c : C g) => Fintype.card {a // label g a=c}
  have hpos (g : G) (c : C g) : 0<length g c := by
    obtain ⟨a,ha⟩ := hs g c
    exact Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
  let coeff (d : ℕ) : ℤ := ∑ g : G, χ g *
    (Nat.card {f : DegreeWeights A k d // ∀ a, f.val (ρ g a)=f.val a} : ℤ)
  have hcoeff (d : ℕ) : (∑ g : G, (χ g : ℝ) * (Nat.card {w : C g → Fin (k+1) //
        (∑ c : C g, length g c * (w c).val)=d} : ℝ)) = (coeff d : ℝ) := by
    unfold coeff
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    rw [fixed_degree_card (ρ g) (label g) (hs g) (hf g) (hc g)]
  have hz (d : ℕ) (hd : d<k) : coeff d=0 := by
    have hn := coefficient_nonneg ρ χ hχ k d
    have hp := coefficient_pos ρ χ hχ k d
    exact le_antisymm (le_of_not_gt (fun h => hminimal d hd (hp.mp h))) hn
  have hk : 0<coeff k := (coefficient_pos ρ χ hχ k k).mpr hexists
  refine ⟨coeff k, by exact_mod_cast hk, ?_⟩
  have h := signed_product_limit length hpos (fun g => (χ g : ℝ)) k
    (fun d hd => by rw [hcoeff, hz d hd]; norm_num)
  rw [hcoeff] at h
  exact h

end TensorExponent
