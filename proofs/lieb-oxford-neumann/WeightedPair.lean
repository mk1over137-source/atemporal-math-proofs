-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHeat

@[expose] public section

/-! # Weighted Gaussian kernel and its asymmetry -/

noncomputable section

namespace Weighted

variable {n : ℕ}

/-- Forward jump density against the given weight. -/
def pair (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ) (x y : Space n) :=
  w x * heatDensity n h ‖T x - y‖

/-- Absolute imbalance between the two orientations, times the jump length. -/
def defect (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ) (z : Space n × Space n) :=
  |pair w T h z.1 z.2 - pair w T h z.2 z.1| * ‖z.1 - z.2‖

end Weighted
