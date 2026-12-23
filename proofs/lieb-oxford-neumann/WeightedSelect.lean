-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel

@[expose] public section

/-! # Penalized selections in the Lipschitz class -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Selection for every penalty, allowing crossings and arbitrary competitor slopes. -/
def Selected (P : Profiles) (D : Domain n) (b : ℝ) : Prop :=
  ∀ (l : ℝ), 0 < l → ∀ p q : Space n, ‖p‖ ≤ b → ‖q‖ ≤ b →
    ∃ u, P.Good u ∧
    (∀ (r t : ℝ) (e : Space n), ‖e‖ = 1 → r ∈ Icc 0 b → t ∈ Icc 0 b →
      p = r • e → q = (-t) • e → Ordered r t e u) ∧
    ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
      cost P D.w l p q u ≤ cost P D.w l p q v

end Weighted
