import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
open Finset

namespace TensorExponent

variable {C R : Type*} [Fintype C] [DecidableEq C] [CommRing R]

def truncated (length : C → ℕ) (k : ℕ) (y : R) : R :=
  ∑ w : C → Fin (k+1), y^(∑ c : C, length c * (w c).val)

theorem truncated_product (length : C → ℕ) (k : ℕ) (y : R) :
    truncated length k y = ∏ c : C, ∑ j ∈ range (k+1), (y^length c)^j := by
  unfold truncated
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => _^j)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.prod_pow_eq_pow_sum]
  simp [pow_mul]

theorem truncated_mul (length : C → ℕ) (k : ℕ) (y : R) :
    truncated length k y * (∏ c : C, (1-y^length c)) =
      ∏ c : C, (1-y^(length c*(k+1))) := by
  rw [truncated_product, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  rw [geom_sum_mul_neg, pow_mul]

end TensorExponent
