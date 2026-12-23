module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Boundary
public import Interaction

@[expose] public section

/-!
# Energy and test-function bounds for separated poles

The normalized Dirichlet form pairs the dipole with a Lipschitz test function.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Difference of the smeared potentials with poles at `v` and `w`. -/
def dipole (B h : ℝ) (v w x : V₃) :=
  smearedPotential B h v x - smearedPotential B h w x

/-- Normalized Dirichlet energy of a function in the ball of radius `B`. -/
def dirichlet (B : ℝ) (f : V₃ → ℝ) := 3/(4*Real.pi) *
  ∫ x in ball (0 : V₃) B, ‖fderiv ℝ f x‖ ^ 2

/-- Normalized integral of the scalar product of the two gradients. -/
def pairing (B : ℝ) (U f : V₃ → ℝ) := 3/(4*Real.pi) *
  ∫ x in ball (0 : V₃) B, ⟪gradient U x, gradient f x⟫_ℝ

/-- For separated poles, the energy identity and a lower bound on the dipole pairing. -/
def RealGreen : Prop := ∀ {B h : ℝ} {v w : V₃}, 0 < h → ‖v‖+h < B → ‖w‖+h < B →
    2*h ≤ dist v w →
    (∃ K : ℝ≥0, LipschitzOnWith K (dipole B h v w) (closedBall 0 B)) ∧
    dirichlet B (dipole B h v w) = 3 * interaction B h v w ∧
    ∀ (f : V₃ → ℝ) (L : ℝ), 0 < L →
      (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) →
      3*(f v - f w - 4*L*h/3) ≤ pairing B (dipole B h v w) f
end Neumann
