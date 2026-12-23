-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedMoment

@[expose] public section

/-! # The dipole estimate on a sphere -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- A bound by the deviation from a constant on an inner sphere. -/
def DipoleBound (D : Domain n) (b δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {P : Profiles} {l r t η s : ℝ} {e : Space n} {u : Space n → ℝ},
    ‖e‖ = 1 → r ∈ Icc 0 b → 0 ≤ t → P.Good u → Ordered r t e u →
    NeumannEquation D P l (r • e) ((-t) • e) u → 0 < η →
    (∀ x, ‖x - r • e‖ = δ → |u x - s| ≤ η) →
    moment D P l δ (r • e) ((-t) • e) e u ≤ C * η

end Weighted
