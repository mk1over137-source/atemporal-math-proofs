module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPlancherel

@[expose] public section

/-!
Express the mean squared difference under translation as a cosine multiplier acting on the
squared modulus of the Fourier transform.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology FourierTransform RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open Real

/-- Squared modulus of the complex Fourier transform of a real field. -/
def spectrum (g : R3 → ℝ) (ξ : R3) := ‖𝓕 (fun x => (g x : ℂ)) ξ‖^2

/-- Normalized spatial integral of the squared translation difference. -/
def jump (g : R3 → ℝ) (v : R3) := ∫ x, (g (x+v)-g x)^2 ∂ν

/-- The spectral density of an integrable square-integrable field is integrable in the
normalized units. -/
theorem spec_integrable {g : R3 → ℝ} (h1 : Integrable g) (h2 : MemLp g 2) :
    Integrable (spectrum g) ν :=
  Y.integrable_raw_iff.mpr ((spec_mem h1.ofReal h2.ofReal).norm.integrable_sq)

/-- Squared distance from a Fourier phase to one in terms of the cosine of its angle. -/
theorem phase_sub (x : ℝ) :
    ‖(Real.fourierChar x : ℂ) - 1‖^2 = 2*(1-cos (2*π*x)) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Circle.norm_coe,
    Complex.normSq_one,map_one,mul_one,Real.fourierChar_apply,Complex.exp_ofReal_mul_I_re]
  ring

/-- Translation followed by subtraction introduces the Fourier phase minus one. -/
theorem spec_translate {f : R3 → ℂ} (hf : Integrable f) (v ξ : R3) :
    𝓕 (fun x => f (x+v) - f x) ξ = ((Real.fourierChar ⟪v,ξ⟫ : ℂ)-1)*𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ R3) f v) ξ
  change 𝓕 (fun x => f (x+v)) ξ = (Real.fourierChar ⟪v,ξ⟫) • 𝓕 f ξ at h
  rw [sub_mul,one_mul,← smul_eq_mul, ← Circle.smul_def, ← h]
  simp only [Real.fourier_eq,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr (hf.comp_add_right v))
    ((Real.fourierIntegral_convergent_iff ξ).mpr hf)

/-- Plancherel converts the squared translation difference to a cosine-weighted spectral
integral. -/
theorem jump_fourier {g : R3 → ℝ} (h1 : Integrable g) (h2 : MemLp g 2) (v : R3) :
    jump g v = ∫ ξ, 2*(1-cos (2*π*⟪v,ξ⟫))*spectrum g ξ ∂ν := by
  let f := fun x => (g x : ℂ)
  have hf : Integrable f := h1.ofReal
  have hf₂ : MemLp f 2 := h2.ofReal
  have he := pl_energy ((hf.comp_add_right v).sub hf)
    ((hf₂.comp_measurePreserving (measurePreserving_add_right volume v)).sub hf₂)
  change (∫ x, ‖f (x+v)-f x‖^2) = ∫ ξ, ‖𝓕 (fun x => f (x+v)-f x) ξ‖^2 at he
  simp_rw [spec_translate hf, norm_mul, mul_pow, phase_sub] at he
  simp only [f, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [jump,Y.integral_raw_eq_real,Y.integral_raw_eq_real,he]
  rfl

end YongLi
