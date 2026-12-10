import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∃ (k : ℕ) (s t : Fin k → ℕ),
      1 ≤ k ∧ (∀ i, 1 ≤ s i) ∧ (∀ i, 1 ≤ t i) ∧
        let word := (List.ofFn fun i : Fin k =>
          List.replicate (s i) false ++ List.replicate (t i) true).flatten
        let adjacent (u v : Fin word.length) : Prop :=
          (u < v ∧ word.get u = false ∧ word.get v = true) ∨
          (v < u ∧ word.get v = false ∧ word.get u = true)
        let S : Matrix (Fin word.length) (Fin word.length) ℝ :=
          Matrix.of fun u v =>
            if u = v then 0 else if adjacent u v then -1 else 1
        let m : ℕ := S.charpoly.roots.toFinset.card
        k + 1 < m ∧ m < 2 * k
