module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceWeight
public import HeatForce

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

/-- Weighted mean square increment under the drifted Gaussian, divided by `2 * h`. -/
def heatDir (B m h : ℝ) (u : V → ℝ) :=
  ∫ x : V, heatWeight B m ‖x‖ * ((∫ y : V, heatDensity h ‖heatDrift B (m*h) x-y‖ *
    (u x-u y)^2)/(2*h))

/-- Weighted integral of the squared violations of the two distance constraints. -/
def heatPenalty (B m s r t : ℝ) (e : V) (u : V → ℝ) :=
  ∫ x : V, heatWeight B m ‖x‖ * heatObstacle s r t e x (u x)

/-- Sum of the nonlocal Dirichlet energy and the scaled obstacle penalty. -/
def heatCost (B m h l s r t : ℝ) (e : V) (u : V → ℝ) :=
  heatDir B m h u + l * heatPenalty B m s r t e u

end Neumann
