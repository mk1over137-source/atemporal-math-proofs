module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Antipodal

@[expose] public section

open scoped NNReal
open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

/-- Ball average, with the integration domain independent of the base point. -/
def ballSmooth (ρ : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ⨍ z in ball (0 : V) ρ, f (x + z)

/-- A penalty density, including its normalization for Lebesgue measure. -/
structure FlatPenalty where
  /-- Continuous nonnegative penalty density that vanishes up to unit slope. -/
  p : ℝ → ℝ
  cont : Continuous p
  nonneg : ∀ q, 0 ≤ p q
  flat : ∀ q ≤ 1, p q = 0
  control : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q, q ≤ 1 + ε + C * p q

/-- Integral of the penalty density at the derivative norm over the ball of radius B. -/
def FlatPenalty.cost (P : FlatPenalty) (B : ℝ) (f : V → ℝ) : ℝ :=
  ∫ x in ball (0 : V) B, P.p ‖fderiv ℝ f x‖

end Neumann
