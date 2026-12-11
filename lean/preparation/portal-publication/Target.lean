import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n s : ℕ, 2 ≤ n → 1 ≤ s → (s * n ^ (s - 1)) % 2 = 1 →
    let Tuple := Fin s → Fin n
    let partitionFunction : ℝ → ℝ := fun x =>
      (Finset.univ.sum (fun permutation : Equiv.Perm (Fin n) =>
        ((Matrix.of (fun (row col : Tuple) =>
          (if row = col then (1 : ℝ) else 0) -
            x * (if row = (fun slot => permutation (col slot)) then 1 else 0))).det)⁻¹)) /
        (Nat.factorial n : ℝ)
    let treeCount : ℕ → ℕ := fun edges =>
      let Vertex := Fin ((s - 1) * edges + 1)
      let Incidence := Fin edges → Fin s → Vertex
      let Tree := {incidence : Incidence //
        (∀ edge, Function.Injective (incidence edge)) ∧
        ∀ u v : Vertex,
          Relation.ReflTransGen (fun a b : Vertex =>
            ∃ (edge : Fin edges) (i j : Fin s),
              incidence edge i = a ∧ incidence edge j = b) u v}
      Nat.card (Set.range (fun tree : Tree =>
        {incidence : Incidence | ∃ (vertexRelabel : Equiv.Perm Vertex)
            (edgeRelabel : Equiv.Perm (Fin edges)),
          ∀ edge slot,
            incidence (edgeRelabel edge) slot = vertexRelabel (tree.val edge slot)}))
    let maximumVertices : ℕ → ℕ := fun k =>
      1 + (s - 1) * k + (Finset.range k).sum (fun i =>
        let cheaperCost := (Finset.range i).sum (fun j => (j + 1) * treeCount (j + 1))
        min (treeCount (i + 1)) ((k - cheaperCost) / (i + 1)))
    let correction :=
      if s = 1 then n * (n - 1) / 2
      else ((Finset.range n).filter (fun k => maximumVertices k < n)).card
    ∃ leadingCoefficient : ℝ, leadingCoefficient ≠ 0 ∧
      Filter.Tendsto (fun x : ℝ => x ^ (n ^ s + correction) * partitionFunction x)
        Filter.atTop (nhds leadingCoefficient)
