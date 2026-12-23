module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import GreenWeak
public import NewtonPair
public import ChargeSymmetry

@[expose] public section

/-!
No Green formula, energy identity or smooth-test reduction is assumed here.
The zero boundary flux and the divergence are properties of the explicit field.
-/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Weak Green identity for every Lipschitz test on the closed ball. -/
theorem exact_green : ExactGreen := by
  intro B h v w hh hv hw
  obtain ⟨hl, W, M, g, hW, hn, hg, hd⟩ := dipole_field_spec hh hv hw
  exact ⟨hl, fun _ _ hf =>
    weak_pairing (by linarith [norm_nonneg v]) hv hw hW hn hg hd hf⟩

/-- The self-energy and the average-test inequality for the actual gradients. -/
theorem real_green : RealGreen := realGreen_of_exactGreen exact_green

/-- Lemma 2 written with the full normalized volume measure made explicit. -/
theorem weak_green_identity {B h : ℝ} {v w : V₃} (hh : 0 < h)
    (hv : ‖v‖+h < B) (hw : ‖w‖+h < B) {f : V₃ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (closedBall 0 B)) :
    3/(4*Real.pi) * (∫ x in ball (0:V₃) B, ⟪gradient (dipole B h v w) x, gradient f x⟫_ℝ) =
      3*((1/(4*Real.pi)) * (∫ x, rho h v x * f x) -
          (1/(4*Real.pi)) * (∫ x, rho h w x * f x)) :=
  (exact_green hh hv hw).2 f hf

end Neumann
