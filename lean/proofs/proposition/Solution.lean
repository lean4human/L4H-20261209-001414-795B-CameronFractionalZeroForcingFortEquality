import Target
import Mathlib

open scoped BigOperators

/-! The graph and finite fort checks are adapted from the Lean4Human formalization
of Mojallal's Question 6.2 (L4H-20261209-001011-7953). The graph is Mojallal's
G₂,₂ (arXiv:2612.08785v1, Figure 2 and Corollary 4.6), with vertices in the order
a, b, c, x₁, x₂, x₃, y₁, y₂, y₃, α, β. -/

private def HasSecondNeighbor (G : SimpleGraph (Fin 11)) (F : Finset (Fin 11)) : Prop :=
  F.Nonempty ∧ ∀ v, v ∉ F → ∀ u ∈ F, G.Adj v u →
    ∃ w ∈ F, G.Adj v w ∧ w ≠ u

private def seedNeighbors (v : Fin 11) : List (Fin 11) :=
  ![[1, 2, 3, 9], [0, 2, 6, 10], [0, 1, 5, 8], [0, 4], [3, 5],
    [2, 4], [1, 7], [6, 8], [2, 7], [0], [1]] v

private def seedGraph : SimpleGraph (Fin 11) where
  Adj v u := u ∈ seedNeighbors v
  symm := by
    constructor
    change ∀ v u : Fin 11, u ∈ seedNeighbors v → v ∈ seedNeighbors u
    decide
  loopless := by
    constructor
    change ∀ v : Fin 11, v ∉ seedNeighbors v
    decide

private def seedCert (i : Fin 4) : Finset (Fin 11) :=
  ![{0, 4, 5, 9, 10}, {1, 7, 8, 9, 10}, {2, 3, 4, 6, 7}, {2, 3, 5, 6, 8}] i

private theorem seed_rule (F : Finset (Fin 11)) (hF : HasSecondNeighbor seedGraph F)
    (v u : Fin 11) (hu : u ∈ seedNeighbors v) :
    v ∈ F ∨ u ∉ F ∨ ∃ w ∈ (seedNeighbors v).erase u, w ∈ F := by
  have nodup : ∀ v : Fin 11, (seedNeighbors v).Nodup := by decide
  refine or_iff_not_imp_left.mpr fun hv => or_iff_not_imp_left.mpr fun huF => ?_
  obtain ⟨w, hwF, hw, hwu⟩ := hF.2 v hv u (by simpa using huF) hu
  exact ⟨w, (nodup v).mem_erase_iff.mpr ⟨hwu, hw⟩, hwF⟩

private theorem seed_hits (F : Finset (Fin 11)) (hF : HasSecondNeighbor seedGraph F) :
    (9 : Fin 11) ∈ F ∨ (3 : Fin 11) ∈ F := by
  have Fne : 0 ∈ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 4 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F ∨ 8 ∈ F ∨ 9 ∈ F ∨ 10 ∈ F := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hF.1
  have F0_1 : 0 ∈ F ∨ 1 ∉ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 1 (by decide)
  have F0_2 : 0 ∈ F ∨ 2 ∉ F ∨ 1 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 2 (by decide)
  have F0_3 : 0 ∈ F ∨ 3 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 3 (by decide)
  have F0_9 : 0 ∈ F ∨ 9 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 9 (by decide)
  have F1_0 : 1 ∈ F ∨ 0 ∉ F ∨ 2 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 0 (by decide)
  have F1_2 : 1 ∈ F ∨ 2 ∉ F ∨ 0 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 2 (by decide)
  have F1_6 : 1 ∈ F ∨ 6 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 6 (by decide)
  have F1_10 : 1 ∈ F ∨ 10 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 10 (by decide)
  have F2_0 : 2 ∈ F ∨ 0 ∉ F ∨ 1 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 0 (by decide)
  have F2_1 : 2 ∈ F ∨ 1 ∉ F ∨ 0 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 1 (by decide)
  have F2_5 : 2 ∈ F ∨ 5 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 5 (by decide)
  have F2_8 : 2 ∈ F ∨ 8 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 8 (by decide)
  have F3_0 : 3 ∈ F ∨ 0 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 0 (by decide)
  have F3_4 : 3 ∈ F ∨ 4 ∉ F ∨ 0 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 4 (by decide)
  have F4_3 : 4 ∈ F ∨ 3 ∉ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 3 (by decide)
  have F4_5 : 4 ∈ F ∨ 5 ∉ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 5 (by decide)
  have F5_2 : 5 ∈ F ∨ 2 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 2 (by decide)
  have F5_4 : 5 ∈ F ∨ 4 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 4 (by decide)
  have F6_1 : 6 ∈ F ∨ 1 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 1 (by decide)
  have F6_7 : 6 ∈ F ∨ 7 ∉ F ∨ 1 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 7 (by decide)
  have F7_6 : 7 ∈ F ∨ 6 ∉ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 6 (by decide)
  have F7_8 : 7 ∈ F ∨ 8 ∉ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 8 (by decide)
  have F8_2 : 8 ∈ F ∨ 2 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 2 (by decide)
  have F8_7 : 8 ∈ F ∨ 7 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 7 (by decide)
  have F9_0 : 9 ∈ F ∨ 0 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 9 0 (by decide)
  have F10_1 : 10 ∈ F ∨ 1 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 10 1 (by decide)
  grind

private theorem seed_intersect (F H : Finset (Fin 11))
    (hF : HasSecondNeighbor seedGraph F) (hH : HasSecondNeighbor seedGraph H) :
    ¬ Disjoint F H := by
  intro hd
  have Fne : 0 ∈ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 4 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F ∨ 8 ∈ F ∨ 9 ∈ F ∨ 10 ∈ F := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hF.1
  have Hne : 0 ∈ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 3 ∈ H ∨ 4 ∈ H ∨ 5 ∈ H ∨ 6 ∈ H ∨ 7 ∈ H ∨ 8 ∈ H ∨ 9 ∈ H ∨ 10 ∈ H := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hH.1
  have F0_1 : 0 ∈ F ∨ 1 ∉ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 1 (by decide)
  have F0_2 : 0 ∈ F ∨ 2 ∉ F ∨ 1 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 2 (by decide)
  have F0_3 : 0 ∈ F ∨ 3 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 3 (by decide)
  have F0_9 : 0 ∈ F ∨ 9 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 9 (by decide)
  have F1_0 : 1 ∈ F ∨ 0 ∉ F ∨ 2 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 0 (by decide)
  have F1_2 : 1 ∈ F ∨ 2 ∉ F ∨ 0 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 2 (by decide)
  have F1_6 : 1 ∈ F ∨ 6 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 6 (by decide)
  have F1_10 : 1 ∈ F ∨ 10 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 10 (by decide)
  have F2_0 : 2 ∈ F ∨ 0 ∉ F ∨ 1 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 0 (by decide)
  have F2_1 : 2 ∈ F ∨ 1 ∉ F ∨ 0 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 1 (by decide)
  have F2_5 : 2 ∈ F ∨ 5 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 5 (by decide)
  have F2_8 : 2 ∈ F ∨ 8 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 8 (by decide)
  have F3_0 : 3 ∈ F ∨ 0 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 0 (by decide)
  have F3_4 : 3 ∈ F ∨ 4 ∉ F ∨ 0 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 4 (by decide)
  have F4_3 : 4 ∈ F ∨ 3 ∉ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 3 (by decide)
  have F4_5 : 4 ∈ F ∨ 5 ∉ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 5 (by decide)
  have F5_2 : 5 ∈ F ∨ 2 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 2 (by decide)
  have F5_4 : 5 ∈ F ∨ 4 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 4 (by decide)
  have F6_1 : 6 ∈ F ∨ 1 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 1 (by decide)
  have F6_7 : 6 ∈ F ∨ 7 ∉ F ∨ 1 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 7 (by decide)
  have F7_6 : 7 ∈ F ∨ 6 ∉ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 6 (by decide)
  have F7_8 : 7 ∈ F ∨ 8 ∉ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 8 (by decide)
  have F8_2 : 8 ∈ F ∨ 2 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 2 (by decide)
  have F8_7 : 8 ∈ F ∨ 7 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 7 (by decide)
  have F9_0 : 9 ∈ F ∨ 0 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 9 0 (by decide)
  have F10_1 : 10 ∈ F ∨ 1 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 10 1 (by decide)
  have H0_1 : 0 ∈ H ∨ 1 ∉ H ∨ 2 ∈ H ∨ 3 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 1 (by decide)
  have H0_2 : 0 ∈ H ∨ 2 ∉ H ∨ 1 ∈ H ∨ 3 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 2 (by decide)
  have H0_3 : 0 ∈ H ∨ 3 ∉ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 3 (by decide)
  have H0_9 : 0 ∈ H ∨ 9 ∉ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 3 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 9 (by decide)
  have H1_0 : 1 ∈ H ∨ 0 ∉ H ∨ 2 ∈ H ∨ 6 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 0 (by decide)
  have H1_2 : 1 ∈ H ∨ 2 ∉ H ∨ 0 ∈ H ∨ 6 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 2 (by decide)
  have H1_6 : 1 ∈ H ∨ 6 ∉ H ∨ 0 ∈ H ∨ 2 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 6 (by decide)
  have H1_10 : 1 ∈ H ∨ 10 ∉ H ∨ 0 ∈ H ∨ 2 ∈ H ∨ 6 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 10 (by decide)
  have H2_0 : 2 ∈ H ∨ 0 ∉ H ∨ 1 ∈ H ∨ 5 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 0 (by decide)
  have H2_1 : 2 ∈ H ∨ 1 ∉ H ∨ 0 ∈ H ∨ 5 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 1 (by decide)
  have H2_5 : 2 ∈ H ∨ 5 ∉ H ∨ 0 ∈ H ∨ 1 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 5 (by decide)
  have H2_8 : 2 ∈ H ∨ 8 ∉ H ∨ 0 ∈ H ∨ 1 ∈ H ∨ 5 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 8 (by decide)
  have H3_0 : 3 ∈ H ∨ 0 ∉ H ∨ 4 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 3 0 (by decide)
  have H3_4 : 3 ∈ H ∨ 4 ∉ H ∨ 0 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 3 4 (by decide)
  have H4_3 : 4 ∈ H ∨ 3 ∉ H ∨ 5 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 4 3 (by decide)
  have H4_5 : 4 ∈ H ∨ 5 ∉ H ∨ 3 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 4 5 (by decide)
  have H5_2 : 5 ∈ H ∨ 2 ∉ H ∨ 4 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 5 2 (by decide)
  have H5_4 : 5 ∈ H ∨ 4 ∉ H ∨ 2 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 5 4 (by decide)
  have H6_1 : 6 ∈ H ∨ 1 ∉ H ∨ 7 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 6 1 (by decide)
  have H6_7 : 6 ∈ H ∨ 7 ∉ H ∨ 1 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 6 7 (by decide)
  have H7_6 : 7 ∈ H ∨ 6 ∉ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 7 6 (by decide)
  have H7_8 : 7 ∈ H ∨ 8 ∉ H ∨ 6 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 7 8 (by decide)
  have H8_2 : 8 ∈ H ∨ 2 ∉ H ∨ 7 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 8 2 (by decide)
  have H8_7 : 8 ∈ H ∨ 7 ∉ H ∨ 2 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 8 7 (by decide)
  have H9_0 : 9 ∈ H ∨ 0 ∉ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 9 0 (by decide)
  have H10_1 : 10 ∈ H ∨ 1 ∉ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 10 1 (by decide)
  have d0 : (0 : Fin 11) ∉ F ∨ (0 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d1 : (1 : Fin 11) ∉ F ∨ (1 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d2 : (2 : Fin 11) ∉ F ∨ (2 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d3 : (3 : Fin 11) ∉ F ∨ (3 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d4 : (4 : Fin 11) ∉ F ∨ (4 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d5 : (5 : Fin 11) ∉ F ∨ (5 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d6 : (6 : Fin 11) ∉ F ∨ (6 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d7 : (7 : Fin 11) ∉ F ∨ (7 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d8 : (8 : Fin 11) ∉ F ∨ (8 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d9 : (9 : Fin 11) ∉ F ∨ (9 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d10 : (10 : Fin 11) ∉ F ∨ (10 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  grind (splits := 20)

private theorem seed_cert_fort (k : Fin 4) : HasSecondNeighbor seedGraph (seedCert k) := by
  fin_cases k <;> unfold HasSecondNeighbor seedGraph <;> decide

private theorem seed_cert_load (v : Fin 11) :
    ((Finset.univ : Finset (Fin 4)).filter (fun i => v ∈ seedCert i)).card ≤ 2 := by
  fin_cases v <;> decide

private theorem seed_weight_lower (w : Fin 11 → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hCert : ∀ j, 1 ≤ ∑ v ∈ seedCert j, w v) :
    2 ≤ ∑ v, w v := by
  classical
  have hLower : (4 : ℝ) ≤ ∑ j, ∑ v ∈ seedCert j, w v := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun j _ => hCert j))
  have hUpper : (∑ j, ∑ v ∈ seedCert j, w v) ≤ 2 * ∑ v, w v := calc
    (∑ j, ∑ v ∈ seedCert j, w v) =
        ∑ j : Fin 4, ∑ v : Fin 11, if v ∈ seedCert j then w v else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : Fin 11, ∑ j : Fin 4, if v ∈ seedCert j then w v else 0 := Finset.sum_comm
    _ ≤ ∑ v : Fin 11, 2 * w v := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast seed_cert_load v) (hw v)
    _ = 2 * ∑ v, w v := (Finset.mul_sum _ _ _).symm
  linarith

private theorem isFort_iff_secondNeighbor (G : SimpleGraph (Fin 11)) (F : Finset (Fin 11)) :
    CameronFortEquality.IsFort G F ↔ HasSecondNeighbor G F := by
  classical
  change (F.Nonempty ∧ ∀ v ∉ F, (F.filter (G.Adj v)).card ≠ 1) ↔ _
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun v hv u hu ha => ?_⟩
    have mem : u ∈ F.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hu, ha⟩
    by_contra! noSecond
    have eq : F.filter (G.Adj v) = {u} := by
      ext w
      simp only [Finset.mem_singleton]
      exact ⟨fun hw => let ⟨hwF, hwAdj⟩ := Finset.mem_filter.mp hw
                       noSecond w hwF hwAdj, fun e => e ▸ mem⟩
    exact h v hv (by simp [eq])
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun v hv hcard => ?_⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have humem : u ∈ F.filter (G.Adj v) := by simp [hu]
    obtain ⟨huF, huAdj⟩ := Finset.mem_filter.mp humem
    obtain ⟨w, hwF, hwAdj, hwu⟩ := h v hv u huF huAdj
    have hw : w ∈ F.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hwF, hwAdj⟩
    exact hwu (by simpa [hu] using hw)

private theorem seed_fortNumber_le : CameronFortEquality.fortNumber seedGraph ≤ 1 := by
  unfold CameronFortEquality.fortNumber
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp, by simp⟩
  intro k hk
  obtain ⟨C, rfl, hforts, hdisjoint⟩ := hk
  apply Finset.card_le_one.mpr
  intro F hF H hH
  by_contra hne
  exact seed_intersect F H ((isFort_iff_secondNeighbor seedGraph F).mp (hforts F hF))
    ((isFort_iff_secondNeighbor seedGraph H).mp (hforts H hH)) (hdisjoint F hF H hH hne)

private theorem seed_zeroForcing_le :
    CameronFortEquality.zeroForcingNumber seedGraph ≤ 2 := by
  unfold CameronFortEquality.zeroForcingNumber
  apply Nat.sInf_le
  refine ⟨{9, 3}, by decide, fun F hF => ?_⟩
  rcases seed_hits F ((isFort_iff_secondNeighbor seedGraph F).mp hF) with h | h
  · exact ⟨9, Finset.mem_inter.mpr ⟨by decide, h⟩⟩
  · exact ⟨3, Finset.mem_inter.mpr ⟨by decide, h⟩⟩

private theorem seed_fractional_ge :
    (2 : ℝ) ≤ CameronFortEquality.fractionalZeroForcingNumber seedGraph := by
  unfold CameronFortEquality.fractionalZeroForcingNumber
  apply le_csInf
  · refine ⟨∑ v : Fin 11, (1 : ℝ), fun _ => 1, rfl, fun _ => zero_le_one, ?_⟩
    intro F hF
    have h := (isFort_iff_secondNeighbor seedGraph F).mp hF
    simpa using (show (1 : ℝ) ≤ F.card by exact_mod_cast h.1.card_pos)
  · rintro z ⟨w, rfl, hw, hc⟩
    exact seed_weight_lower w hw fun j =>
      hc _ ((isFort_iff_secondNeighbor seedGraph (seedCert j)).mpr (seed_cert_fort j))

private theorem fractional_le_zeroForcing (n : ℕ) (G : SimpleGraph (Fin n)) :
    CameronFortEquality.fractionalZeroForcingNumber G ≤
      (CameronFortEquality.zeroForcingNumber G : ℝ) := by
  classical
  have hExists : {k | ∃ S : Finset (Fin n), S.card = k ∧
      ∀ F, CameronFortEquality.IsFort G F → (S ∩ F).Nonempty}.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro F hF
    simpa using (show F.Nonempty from hF.1)
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem hExists
  change S.card = CameronFortEquality.zeroForcingNumber G at hcard
  rw [← hcard]
  unfold CameronFortEquality.fractionalZeroForcingNumber
  refine csInf_le ⟨0, ?_⟩ ?_
  · rintro z ⟨w, rfl, hw, _⟩
    exact Finset.sum_nonneg fun v _ => hw v
  · let w (v : Fin n) : ℝ := if v ∈ S then 1 else 0
    have hw (v : Fin n) : 0 ≤ w v := by simp [w, apply_ite]
    refine ⟨w, by simp [w], hw, ?_⟩
    intro F hF
    obtain ⟨v, hv⟩ := hS F hF
    obtain ⟨hvS, hvF⟩ := Finset.mem_inter.mp hv
    exact (show (1 : ℝ) = w v by simp [w, hvS]).le.trans
      (Finset.single_le_sum (fun u _ => hw u) hvF)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hZ : (CameronFortEquality.zeroForcingNumber seedGraph : ℝ) ≤ 2 := by
    exact_mod_cast seed_zeroForcing_le
  have heq := le_antisymm (fractional_le_zeroForcing 11 seedGraph)
    (hZ.trans seed_fractional_ge)
  have hintegral : 2 ≤ CameronFortEquality.zeroForcingNumber seedGraph := by
    exact_mod_cast seed_fractional_ge.trans (fractional_le_zeroForcing 11 seedGraph)
  have hfort := (h 11 seedGraph).mp heq
  have hle := seed_fortNumber_le
  omega
