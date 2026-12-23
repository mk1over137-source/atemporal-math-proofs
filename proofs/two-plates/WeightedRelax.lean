-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel

@[expose] public section

/-! # The L² relaxation of the weighted Dirichlet integral -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Epigraph of the L² relaxation from Lipschitz restrictions. Both errors can
be made arbitrarily small using a single approximant, with no prescribed slope. -/
def Upper (D : Domain n) (u : Space n → ℝ) (C : ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧
  ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
    Integrable (fun x => D.w x * (v x - u x) ^ 2) ∧
    (∫ x, D.w x * (v x - u x) ^ 2) ≤ ε ∧ energy D.w v ≤ C + ε

/-- Admissibility up to a null set, with no trace constraint. -/
def Feasible (P : Profiles) (D : Domain n) (p q : Space n) (u : Space n → ℝ) : Prop :=
  ∀ᵐ x, ‖x‖ < D.B → P.L ‖x - p‖ ≤ u x ∧ u x ≤ P.U ‖x - q‖

end Weighted
