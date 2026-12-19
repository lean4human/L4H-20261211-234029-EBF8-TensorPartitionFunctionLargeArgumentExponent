import DeterminantLimit
import WeightMinimum
import TensorSign

open Equiv Finset Filter Matrix
open scoped BigOperators Topology

namespace TensorExponent

def diagonalRepresentation (n s : ℕ) : Perm (Fin n) →* Perm (Fin s → Fin n) where
  toFun g := Equiv.piCongrRight (fun _ => g)
  map_one' := by ext f i; rfl
  map_mul' g h := by ext f i; rfl

def integerSign (n : ℕ) : Perm (Fin n) →* ℤ :=
  (Units.coeHom ℤ).comp Perm.sign

theorem integerSign_values (n : ℕ) (g : Perm (Fin n)) :
    integerSign n g=1 ∨ integerSign n g= -1 := by
  rcases Int.units_eq_one_or (Perm.sign g) with h|h <;> simp [integerSign,h]

theorem tensor_sign_eq (n s : ℕ) (hs : 1≤s) (hp : (s*n^(s-1))%2=1)
    (g : Perm (Fin n)) :
    (Perm.sign (diagonalRepresentation n s g) : ℝ) = (integerSign n g : ℝ) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  change (Perm.sign (Equiv.piCongrRight (fun _ : Fin (s+1) => g)) : ℝ) = _
  rw [diagonal_sign, Fintype.card_fin]
  have ho : Odd ((s+1)*n^s) := by
    rw [Nat.odd_iff]
    simpa [Nat.succ_eq_add_one] using hp
  rcases Int.units_eq_one_or (Perm.sign g) with h|h <;> simp [integerSign,h,ho.neg_one_pow]

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix
open scoped BigOperators Topology

theorem tensor_limit_from_minimum (n s k : ℕ) (hs : 1≤s) (hp : (s*n^(s-1))%2=1)
    (hmin : ∀ f : (Fin s → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) → k≤∑ a, f a)
    (hreal : ∃ f : (Fin s → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) ∧ (∑ a, f a)=k) :
    ∃ z : ℝ, z≠0 ∧ Tendsto (fun x : ℝ =>
      x^(n^s+k) * ((∑ g : Perm (Fin n), (cycleMatrix (diagonalRepresentation n s g) x).det⁻¹) /
        (Nat.factorial n : ℝ))) atTop (𝓝 z) := by
  classical
  have hsign (g : Perm (Fin n)) : integerSign n g=1 ↔ Perm.sign g=1 := by
    change (↑(Perm.sign g) : ℤ)=1 ↔ _
    exact ⟨fun h => Units.ext (by simpa using h), fun h => by simp [h]⟩
  have hm := finite_weight_minimum (diagonalRepresentation n s) (integerSign n) k
    (fun f hf => hmin f (fun g hg => (hsign g).mp (hf g hg)))
    (by obtain ⟨f,hf,he⟩ := hreal; exact ⟨f, fun g hg => (hsign g).mpr (hf g hg),he⟩)
  obtain ⟨z,hz,hl⟩ := partition_limit (diagonalRepresentation n s) (integerSign n)
    (integerSign_values n) (tensor_sign_eq n s hs hp) k hm.1 hm.2
  refine ⟨z,hz,?_⟩
  simpa [Fintype.card_fun, Fintype.card_perm] using hl

end TensorExponent

namespace TensorExponent

open Equiv Finset Filter Matrix
open scoped BigOperators Topology

def rankOneEquiv (n : ℕ) : (Fin 1 → Fin n) ≃ Fin n :=
  { toFun := fun a => a 0
    invFun := fun j _ => j
    left_inv := fun a => funext (fun i => by rw [show i=0 from Subsingleton.elim _ _])
    right_inv := fun _ => rfl }

theorem rank_one_minimum_transport (n : ℕ) :
    (∀ f : (Fin 1 → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) →
        n*(n-1)/2≤∑ a, f a) ∧
    (∃ f : (Fin 1 → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) ∧
        (∑ a, f a)=n*(n-1)/2) := by
  classical
  let e := rankOneEquiv n
  obtain ⟨hm,hr⟩ := rankOne_minimum n
  constructor
  · intro f hf
    have hh := hm (fun i => f (e.symm i)) (fun g hg => hf g (fun a => by
      have h := hg (e a)
      change f (fun _ => g (a 0)) = f (fun _ => a 0) at h
      have ha : (fun _ : Fin 1 => a 0)=a := by funext i; rw [show i=0 from Subsingleton.elim _ _]
      have hg' : (fun _ : Fin 1 => g (a 0)) = (fun i => g (a i)) := by funext i; rw [show i=0 from Subsingleton.elim _ _]
      rw [ha,hg'] at h
      exact h))
    rw [Equiv.sum_comp e.symm] at hh
    exact hh
  · obtain ⟨f,hf,hs⟩ := hr
    refine ⟨f ∘ e, ?_, ?_⟩
    · intro g hg
      apply hf g
      intro i
      exact hg (e.symm i)
    · change (∑ a, f (e a)) = _
      rw [Equiv.sum_comp e f,hs]

end TensorExponent
