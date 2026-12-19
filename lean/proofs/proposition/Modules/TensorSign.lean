import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

open Equiv
open scoped BigOperators

namespace TensorExponent

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem sign_prod (a : Perm A) (b : Perm B) :
    Perm.sign (Equiv.prodCongr a b) = Perm.sign a ^ Fintype.card B * Perm.sign b ^ Fintype.card A := by
  have h : Equiv.prodCongr a b = (Equiv.prodCongrLeft (fun _ : B => a)) * (Equiv.prodCongrRight (fun _ : A => b)) := by
    ext x <;> rfl
  rw [h,map_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight]
  simp

theorem block_even (a : Perm A) (h : Even (Fintype.card B)) :
    Perm.sign (Equiv.prodCongr a (Equiv.refl B)) = 1 := by
  rw [sign_prod]
  have ha := Int.units_eq_one_or (Perm.sign a)
  rcases ha with h1|h1
  · simp [h1]
  · simp [h1,h.neg_one_pow]

theorem diagonal_sign (a : Perm A) (s : ℕ) :
    Perm.sign (Equiv.piCongrRight (fun _ : Fin (s+1) => a)) =
      Perm.sign a ^ ((s+1) * Fintype.card A ^ s) := by
  induction s with
  | zero =>
    let e : (Fin 1 → A) ≃ A := ⟨fun f => f 0, fun x _ => x, by intro f; funext i; have hi : i = 0 := Subsingleton.elim _ _; rw [hi], by intro; rfl⟩
    have h : e.permCongr (Equiv.piCongrRight (fun _ : Fin 1 => a)) = a := by ext x; rfl
    have hs := congrArg Perm.sign h
    rw [Perm.sign_permCongr] at hs
    simpa using hs
  | succ s ih =>
    let e := Fin.consEquiv (fun _ : Fin (s+2) => A)
    have h : e.permCongr (Equiv.prodCongr a (Equiv.piCongrRight (fun _ : Fin (s+1) => a))) =
        Equiv.piCongrRight (fun _ : Fin (s+2) => a) := by
      ext f i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [← h, Perm.sign_permCongr, sign_prod, ih]
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    simp only [pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    simp only [Nat.mul_comm]; omega

theorem vertex_sign_of_incidence_sign (a : Perm A) (b : Perm B) {s : ℕ} (hs : Odd s)
    (h : Perm.sign (Equiv.sumCongr a b) =
      Perm.sign (Equiv.prodCongr b (Equiv.refl (Fin s)))) :
    Perm.sign a = 1 := by
  rw [Perm.sign_sumCongr, sign_prod, Perm.sign_refl, one_pow, mul_one, Fintype.card_fin] at h
  have hb : Perm.sign b ^ s = Perm.sign b := by
    rcases Int.units_eq_one_or (Perm.sign b) with h1 | h1
    · simp [h1]
    · simp [h1, hs.neg_one_pow]
  rw [hb] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

omit [Fintype B] [DecidableEq B] in
theorem swap_odd_blocks (h : Odd (Fintype.card A)) :
    Perm.sign (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl A)) = -1 := by
  rw [sign_prod, Perm.sign_swap (by decide), Perm.sign_refl, one_pow, mul_one, h.neg_one_pow]

end TensorExponent
