-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDipoleBound

@[expose] public section

/-! # Uniformity of the dipole estimate on shrinking spheres -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ}

/-- A single constant controls the dipole estimate after scaling by the radius. -/
def UniformDipoleBound (D : Domain n) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → b + δ < D.B →
    ∀ {P : Profiles} {l r t η s : ℝ} {e : Space n} {u : Space n → ℝ},
      ‖e‖ = 1 → r ∈ Icc 0 b → r + δ < b → 0 ≤ t → P.Good u → Ordered r t e u →
      NeumannEquation D P l (r • e) ((-t) • e) u → 0 < η →
      (∀ x, ‖x - r • e‖ = δ → |u x - s| ≤ η) →
      moment D P l δ (r • e) ((-t) • e) e u ≤ C / δ * η

end Weighted
