-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate
public import WeightedNeumann

@[expose] public section

/-! # The regularized axial dipole -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Continuous regularization of the axial harmonic dipole inside radius δ. -/
def dipole (δ : ℝ) (p e x : Space n) := ⟪x - p, e⟫_ℝ / (max δ ‖x - p‖) ^ n

end Weighted
