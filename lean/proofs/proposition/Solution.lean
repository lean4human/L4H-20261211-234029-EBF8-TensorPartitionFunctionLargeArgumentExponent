import Target
import Minimum
import TensorLimit

open Equiv Finset Filter Matrix
open scoped BigOperators Topology
open TensorExponent

theorem wishpool_solution : wishpool_target_prop := by
  intro n s hn hs hp
  let k := if s=1 then n*(n-1)/2
    else ((range n).filter (fun k => maximum (treeCount s) s k < n)).card
  have hm :
      (∀ f : (Fin s → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) → k≤∑ a, f a) ∧
      (∃ f : (Fin s → Fin n) → ℕ, (∀ g : Perm (Fin n),
      (∀ a, f (fun i => g (a i))=f a) → Perm.sign g=1) ∧ (∑ a, f a)=k) := by
    by_cases he : s=1
    · subst s
      simpa [k] using rank_one_minimum_transport n
    · have ho : Odd s := by
        rw [Nat.odd_iff]
        have h := Nat.mul_mod s (n^(s-1)) 2
        rw [hp] at h
        have ha := Nat.mod_lt s (by decide : 0<2)
        have hb := Nat.mod_lt (n^(s-1)) (by decide : 0<2)
        by_contra hn
        have hz : s%2=0 := by omega
        rw [hz,zero_mul,Nat.zero_mod] at h
        omega
      simpa [k,he] using higher_rank_minimum n s (by omega) (by omega) ho
  obtain ⟨z,hz,hl⟩ := tensor_limit_from_minimum n s k hs hp hm.1 hm.2
  refine ⟨z,hz,?_⟩
  have ek : k = (if s=1 then n*(n-1)/2 else
      ((range n).filter (fun j => 1+(s-1)*j+
        ∑ i ∈ range j, min (treeCount s (i+1)) ((j-cheaper (treeCount s) i)/(i+1))<n)).card) := by
    simp only [k,maximum_unfold]
  rw [ek] at hl
  exact hl
