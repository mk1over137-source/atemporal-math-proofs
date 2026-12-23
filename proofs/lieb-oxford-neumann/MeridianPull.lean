module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianBand

@[expose] public section

/-!
# Exact pullback density for a localized axial translation

In the transition annulus let κ be the constant slope of the translation
profile, τ the translation parameter and w the cosine of the polar angle.
The axial Jacobian is J = 1 + τκw. The old gradient is g = (U,W).
If n is the outward radial unit vector about the selected center then
the new gradient is g − (τκ/J) W n. The computation below concerns
the resulting energy integral in the original coordinates.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b σ τ : ℝ} {x : H}
namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Jacobian factor of the axial slide at polar cosine w. -/
def axialJac (κ τ w : ℝ) : ℝ := 1 + τ*(κ*w)

/-- Radial and axial gradient components at the point swept out by p. -/
def sliceGrad (c : ℝ) (p : H) : H :=
  (D.U (sweep c p),D.W (sweep c p))

/-- Radial direction from the moving center scaled by the axial derivative. -/
def loadVec (c : ℝ) (p : H) : H :=
  ((sweep c p).1 / p.1 * D.W (sweep c p), p.2 * D.W (sweep c p))

/-- Gradient components after applying the inverse differential of the slide. -/
def pullGrad (c κ τ : ℝ) (p : H) : H :=
  D.sliceGrad c p - (τ*κ / axialJac κ τ p.2) • D.loadVec c p

/-- Change in energy density weighted by the squared shell radius. -/
def workDensity (L : D.Mechanics) (c κ τ : ℝ) (p : H) : ℝ :=
  p.1^2 * (axialJac κ τ p.2 * L.G (D.pullGrad c κ τ p) - L.G (D.sliceGrad c p))

/-- Derivative of the weighted energy change with respect to the slide parameter τ. -/
def densityRate (L : D.Mechanics) (c κ τ : ℝ) (p : H) : ℝ :=
  p.1^2 * (κ*p.2 * L.G (D.pullGrad c κ τ p) +
    axialJac κ τ p.2 * (fderiv ℝ L.G (D.pullGrad c κ τ p))
      (-((κ / (axialJac κ τ p.2)^2) • D.loadVec c p)))

/-- Normalization 3/(2π) times the integral over the azimuthal angle. -/
def work (L : D.Mechanics) (c σ τ : ℝ) : ℝ :=
  3 * ∫ p in D.band, D.workDensity L c (-σ / D.width) τ p

@[simp] theorem work_zero (L : D.Mechanics) (c σ : ℝ) : D.work L c σ 0 = 0 := by
  simp [work,workDensity,pullGrad,axialJac]

variable {κ w : ℝ} {p : H}

theorem axialJac_deriv (κ w τ : ℝ) :
    HasDerivAt (fun t => axialJac κ t w) (κ*w) τ := by
  simpa only [one_mul,axialJac] using (((hasDerivAt_id' τ).mul_const (κ*w)).const_add 1)

theorem density_deriv (L : D.Mechanics) (c : ℝ) (hj : axialJac κ τ p.2 ≠ 0) :
    HasDerivAt (fun t => D.workDensity L c κ t p) (D.densityRate L c κ τ p) τ := by
  have hJ := axialJac_deriv κ p.2 τ
  have hβ : HasDerivAt (fun t => t*κ / axialJac κ t p.2) (κ / (axialJac κ τ p.2)^2) τ := by
    convert! (((hasDerivAt_id' τ).mul_const κ).div hJ hj) using 1
    unfold axialJac
    ring
  have hY : HasDerivAt (fun t => D.pullGrad c κ t p)
      (-((κ / (axialJac κ τ p.2)^2) • D.loadVec c p)) τ :=
    (hβ.smul_const (D.loadVec c p)).const_sub (D.sliceGrad c p)
  have hG := ((L.smooth.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt τ hY
  exact ((hJ.mul hG).sub_const (L.G (D.sliceGrad c p))).const_mul (p.1^2)

theorem grad_continuous (L : D.Mechanics) (hc : c = r ∨ c = -t) :
    ContinuousOn (D.sliceGrad c) D.band :=
  (L.hU.prodMk L.hW).comp' (sweep_continuous c).continuousOn (D.sweep_mem hc)

theorem load_continuous (L : D.Mechanics) (hc : c = r ∨ c = -t) :
    ContinuousOn (D.loadVec c) D.band := by
  have hw := L.hW.comp' (sweep_continuous c).continuousOn (D.sweep_mem hc)
  have hp : ContinuousOn (fun p => (sweep c p).1 / p.1) D.band :=
    (sweep_continuous c).fst.continuousOn.div₀ continuous_fst.continuousOn
      fun _ h => (D.radius_bounds h.1).1.ne'
  exact (hp.mul hw).prodMk (continuous_snd.continuousOn.mul hw)

theorem density_continuous (L : D.Mechanics) (hc : c = r ∨ c = -t)
    {I : Set ℝ} (hj : ∀ y ∈ I ×ˢ D.band, axialJac κ y.1 y.2.2 ≠ 0) :
    ContinuousOn (fun y : ℝ × H => D.workDensity L c κ y.1 y.2) (I ×ˢ D.band) ∧
    ContinuousOn (fun y : ℝ × H => D.densityRate L c κ y.1 y.2) (I ×ˢ D.band) := by
  have hJ : ContinuousOn (fun y : ℝ × H => axialJac κ y.1 y.2.2) (I ×ˢ D.band) := by
    unfold axialJac
    fun_prop
  have hv : ContinuousOn (fun y : ℝ × H => D.loadVec c y.2) (I ×ˢ D.band) :=
    (D.load_continuous L hc).comp' continuous_snd.continuousOn (fun _ h => h.2)
  have hg : ContinuousOn (fun y : ℝ × H => D.sliceGrad c y.2) (I ×ˢ D.band) :=
    (D.grad_continuous L hc).comp' continuous_snd.continuousOn (fun _ h => h.2)
  have hY : ContinuousOn (fun y : ℝ × H => D.pullGrad c κ y.1 y.2) (I ×ˢ D.band) :=
    hg.sub ((((continuous_fst.continuousOn.mul continuousOn_const).div₀ hJ hj)).smul hv)
  have hG := L.smooth.continuous.comp_continuousOn hY
  have hβ : ContinuousOn (fun y : ℝ × H => κ / (axialJac κ y.1 y.2.2)^2) (I ×ˢ D.band) :=
    continuousOn_const.div₀ (hJ.pow 2) (fun y hy => pow_ne_zero _ (hj y hy))
  have hT := ((L.smooth.continuous_fderiv one_ne_zero).comp_continuousOn hY).clm_apply
    (hβ.smul hv).neg
  have hR : ContinuousOn (fun y : ℝ × H => y.2.1^2) (I ×ˢ D.band) := by fun_prop
  exact ⟨hR.mul ((hJ.mul hG).sub (L.smooth.continuous.comp_continuousOn hg)),
    hR.mul (((continuousOn_const.mul continuous_snd.snd.continuousOn).mul hG).add
      (hJ.mul hT))⟩

end MeridianData
end Neumann
