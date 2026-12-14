import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate

/-- The Catalan triangle entry at row n + 2 and column n, as a binomial difference. -/
def CaldwellSecondDiagonal.birthCount (n : ℕ) : ℕ :=
  Nat.choose (2 * n + 2) n -
    (if n = 0 then 0 else Nat.choose (2 * n + 2) (n - 1))

/-- The edge from u to v in a stage containing both vertices.
The root has no incoming edge. -/
def CaldwellSecondDiagonal.IsEdge (root : ℕ) (parent : ℕ → ℕ) (u v : ℕ) : Prop :=
  v ≠ root ∧ parent v = u

/-- Membership in the subtree rooted at v, including v by zero parent steps. -/
def CaldwellSecondDiagonal.IsSubtreeVertex (vertices : Finset ℕ) (parent : ℕ → ℕ) (v u : ℕ) : Prop :=
  u ∈ vertices ∧ ∃ d : ℕ, (parent^[d]) u = v

/-- The earlier stage is isomorphic to the induced subtree at v,
with all labels increased by the label of v. -/
def CaldwellSecondDiagonal.HasShiftedSubtree (earlier current : Finset ℕ) (root : ℕ)
    (parent label : ℕ → ℕ) (v : ℕ) : Prop :=
  ∃ f : {u : ℕ // u ∈ earlier} ≃ {u : ℕ // CaldwellSecondDiagonal.IsSubtreeVertex current parent v u},
    (∃ r : {u : ℕ // u ∈ earlier}, r.val = root ∧ (f r).val = v) ∧
    (∀ a b, CaldwellSecondDiagonal.IsEdge root parent a.val b.val ↔
      CaldwellSecondDiagonal.IsEdge root parent (f a).val (f b).val) ∧
    (∀ a, label (f a).val = label a.val + label v)

/-- Caldwell et al., §3.2, p. 13, the existence question for the second diagonal. -/
def wishpool_target_prop : Prop :=
  ∃ (vertices : ℕ → Finset ℕ) (root : ℕ) (parent label : ℕ → ℕ),
    -- The root's parent is a bookkeeping value excluded from the edge relation.
    vertices 0 = {root} ∧ label root = 0 ∧ parent root = root ∧
    -- Axiom 1. The shared parent and label maps preserve the old graph.
    (∀ n : ℕ, vertices n ⊆ vertices (n + 1) ∧
      (vertices (n + 1) \ vertices n).card = CaldwellSecondDiagonal.birthCount (n + 1) ∧
      ∀ v ∈ vertices (n + 1) \ vertices n, label v = n + 1) ∧
    -- Each stage is an outward rooted tree.
    (∀ (n : ℕ) (v : ℕ), v ∈ vertices n →
      parent v ∈ vertices n ∧ ∃ d : ℕ, (parent^[d]) v = root) ∧
    -- Axiom 2. Compare the whole rooted subtree with an earlier or current stage.
    (∀ (n : ℕ) (v : ℕ), v ∈ vertices n →
      ∃ k : ℕ, k ≤ n ∧ CaldwellSecondDiagonal.HasShiftedSubtree (vertices k) (vertices n) root parent label v) ∧
    -- Axiom 3. Every vertex with no outgoing edge has the stage label.
    (∀ (n : ℕ) (v : ℕ), v ∈ vertices n →
      (∀ w ∈ vertices n, ¬ CaldwellSecondDiagonal.IsEdge root parent v w) → label v = n)
