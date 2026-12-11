import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

def wishpool_target_prop : Prop :=
  let qualifies (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
    let closedNeighborhood (u w : Fin n) : Prop := w = u ∨ G.Adj u w
    let noTrueTwins : Prop :=
      ∀ u v : Fin n, G.Adj u v →
        ¬ (∀ w : Fin n, closedNeighborhood u w ↔ closedNeighborhood v w)
    let allPowersWellCovered : Prop :=
      ∀ d : ℕ, 1 ≤ d →
        let powerAdj (u v : Fin n) : Prop := u ≠ v ∧ G.dist u v ≤ d
        let maximalIndependent (I : Finset (Fin n)) : Prop :=
          (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ powerAdj u v) ∧
          (∀ v ∉ I, ∃ u ∈ I, powerAdj v u)
        ∀ I J : Finset (Fin n),
          maximalIndependent I → maximalIndependent J → I.card = J.card
    G.Connected ∧ G.diam = 3 ∧ noTrueTwins ∧ allPowersWellCovered
  ∃ (count : ℕ) (order : Fin count → ℕ)
    (representative : (i : Fin count) → SimpleGraph (Fin (order i))),
    (∀ i : Fin count, qualifies (order i) (representative i)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), qualifies n G →
        ∃ (i : Fin count) (e : Fin n ≃ Fin (order i)),
          ∀ u v : Fin n, G.Adj u v ↔ (representative i).Adj (e u) (e v)
