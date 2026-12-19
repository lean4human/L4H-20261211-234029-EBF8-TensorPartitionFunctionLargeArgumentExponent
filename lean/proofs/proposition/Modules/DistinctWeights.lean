import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
open Finset

namespace TensorExponent

theorem strictMono_ge {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (i : Fin n) : i.val ≤ f i := by
  induction h : i.val generalizing i with
  | zero => omega
  | succ j ih =>
    let p : Fin n := ⟨j,by omega⟩
    have hp : p < i := by change j < i.val; omega
    have hle := ih p rfl
    have ht := hf hp
    omega

theorem distinctWeight {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    n*(n-1)/2 ≤ ∑ i, f i := by
  classical
  let S := Finset.univ.image f
  have hc : S.card = n := by simp [S, Finset.card_image_of_injective _ hf]
  let e := S.orderEmbOfFin hc
  have hb : (∑ i : Fin n, i.val) ≤ ∑ i : Fin n, e i :=
    Finset.sum_le_sum fun i _ => strictMono_ge e.strictMono i
  have hsum : (∑ i : Fin n, e i) = ∑ i, f i := by
    calc
      (∑ i : Fin n, e i) = ∑ a ∈ Finset.univ.image e, a := by
        symm
        exact Finset.sum_image (fun a _ b _ h => e.injective h)
      _ = ∑ a ∈ S, a := by rw [S.image_orderEmbOfFin_univ hc]
      _ = ∑ i, f i := Finset.sum_image (fun a _ b _ h => hf h)
  rw [hsum] at hb
  rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range] 
  exact hb

end TensorExponent
