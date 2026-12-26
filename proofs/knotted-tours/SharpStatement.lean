-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import ShuffleTours
public import MinorSampling

/-! # Uniform upper bound for integer-valued two-arrow statistics -/

@[expose] public section

open Equiv EightTrials CassonGauss ExchangeMinor
open scoped BigOperators
namespace SharpTour

/-- E is independent of the size, crossing table, tie rule and target. -/
def Upper (E : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {C : Cross (Fin n)}, Reciprocal C → Witnesses C →
    ∀ (tie : Tie n), (∀ x, ∃ z : ℤ, tourSum C tie x = z) → ∀ u : ℝ,
    (𝔼 x, if tourSum C tie x = u then (1:ℝ) else 0) ≤ E / (n:ℝ)^2

end SharpTour
