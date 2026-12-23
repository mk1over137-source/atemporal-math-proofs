module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Charge
public import RealGreen

@[expose] public section

/-!
# Exact Green identity for the smeared dipole

This formulation uses charge averages and allows the smoothing balls to overlap.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Lipschitz regularity and the exact test-function identity for the smeared dipole. -/
def ExactGreen : Prop := ∀ {B h : ℝ} {v w : V₃}, 0 < h → ‖v‖+h < B → ‖w‖+h < B →
    (∃ K : ℝ≥0, LipschitzOnWith K (dipole B h v w) (closedBall 0 B)) ∧
    ∀ (f : V₃ → ℝ) {K : ℝ≥0}, LipschitzOnWith K f (closedBall 0 B) →
      pairing B (dipole B h v w) f = 3*(avg h v f - avg h w f)
end Neumann
