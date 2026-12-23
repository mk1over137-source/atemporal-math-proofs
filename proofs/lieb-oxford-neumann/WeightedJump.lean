-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHeat
public import WeightedEnergy

@[expose] public section

/-! # Weighted energy of a Gaussian jump -/

noncomputable section

namespace Weighted

open MeasureTheory

/-- The expected squared increment per twice the time step, integrated against `w`. -/
def jump {n : ℕ} (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ) (u : Space n → ℝ) :=
  ∫ x, w x * ((∫ y, heatDensity n h ‖T x-y‖ * (u x-u y)^2)/(2*h))

end Weighted
