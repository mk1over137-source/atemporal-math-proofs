-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedWeak

@[expose] public section

/-! # Scalar smoothing of a field -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Average the field against translates of a reflected kernel. -/
def smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Space n → ℝ) (f : Space n → E) (z : Space n) : E :=
  ∫ y, k (z - y) • f y

end Weighted
