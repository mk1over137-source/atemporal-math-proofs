-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSobolev

@[expose] public section

/-! # Distributional first derivatives on the open ball -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff

/-- The two fields and their distributional identity on the open ball alone. -/
def BallWeak (B : ℝ) (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball 0 B)) ∧
  MemLp G 2 (volume.restrict (ball 0 B)) ∧
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 B →
    ∀ v : Space n, (∫ x in ball 0 B, φ x * G x v) =
      -(∫ x in ball 0 B, fderiv ℝ φ x v * u x)

/-- Distributional H¹ with the same ambient measurability convention as the graph.
Tests are smooth and compactly supported inside the ball. -/
def WeakH1 (D : Domain n) (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ BallWeak D.B u G

end Weighted
