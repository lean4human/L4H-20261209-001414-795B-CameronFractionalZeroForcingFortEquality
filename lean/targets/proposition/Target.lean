import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.Algebra.Ring.Real

open scoped BigOperators

/-- A fort is nonempty and has no outside vertex with exactly one neighbor in it. -/
def CameronFortEquality.IsFort {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) : Prop := by
  classical
  exact F.Nonempty ∧ ∀ v ∉ F, (F.filter (G.Adj v)).card ≠ 1

/-- The maximum cardinality of a pairwise disjoint family of forts. -/
noncomputable def CameronFortEquality.fortNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {k | ∃ C : Finset (Finset (Fin n)), C.card = k ∧
    (∀ F ∈ C, CameronFortEquality.IsFort G F) ∧
    ∀ F ∈ C, ∀ H ∈ C, F ≠ H → Disjoint F H}

/-- By Cameron et al., Theorem 1.4, meeting every fort is equivalent to zero forcing. -/
noncomputable def CameronFortEquality.zeroForcingNumber {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n), S.card = k ∧
    ∀ F, CameronFortEquality.IsFort G F → (S ∩ F).Nonempty}

/-- The minimum total weight of a nonnegative real cover of the forts. -/
noncomputable def CameronFortEquality.fractionalZeroForcingNumber {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℝ :=
  sInf {z | ∃ w : Fin n → ℝ, z = ∑ v, w v ∧
    (∀ v, 0 ≤ w v) ∧ ∀ F, CameronFortEquality.IsFort G F → 1 ≤ ∑ v ∈ F, w v}

/-- Cameron et al., arXiv:2310.17904v3, §4.1, Question 4.17. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (CameronFortEquality.fractionalZeroForcingNumber G =
      (CameronFortEquality.zeroForcingNumber G : ℝ)) ↔
    CameronFortEquality.fortNumber G = CameronFortEquality.zeroForcingNumber G
