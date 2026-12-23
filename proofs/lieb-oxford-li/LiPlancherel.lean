module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import Mathlib.Analysis.Fourier.LpSpace
public import LiReduction

@[expose] public section
/-! Plancherel for the ordinary integral transform of an integrable
square-integrable function, using compactly supported smooth tests. -/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology FourierTransform RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open scoped SchwartzMap ContDiff
open Real
variable {f : R3 → ℂ}

/-- Integrability gives a continuous pointwise Fourier transform. -/
theorem spec_continuous (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- For an integrable square-integrable function, the Hilbert space and integral transforms
agree almost everywhere. -/
theorem spec_agrees (hf : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure R3)) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (spec_continuous hf).locallyIntegrable
  intro g hg hgc
  have hk : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := hk.toSchwartzMap hd
  have he : (innerₗ R3).flip = innerₗ R3 := by
    ext x y
    exact real_inner_comm x y
  have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ R3) Real.continuous_fourierChar (innerSL ℝ).continuous₂ (φ.integrable (μ:=volume)) hf
  rw [he] at ht
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h2.toLp f)) φ := by
      simp [φ,Lp.toTemperedDistribution_apply]
    _ = ∫ x, 𝓕 φ x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae ((h2.coeFn_toLp).mono fun x hx => congrArg (fun t : ℂ => 𝓕 φ x • t) hx)
    _ = ∫ x, φ x • 𝓕 f x := ht
    _ = _ := by simp [φ]

/-- The integral transform is square-integrable by agreement with its Hilbert space
representative. -/
theorem spec_mem (hf : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (Lp.memLp _).ae_eq (spec_agrees hf h2)

/-- The integral of the squared norm of any representative equals the squared norm of its
class. -/
theorem pl_square {F : Lp ℂ 2 (volume : Measure R3)} (h : F =ᵐ[volume] f) :
    (∫ x, ‖f x‖^2) = ‖F‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Plancherel identity for the pointwise Fourier transform on three-dimensional space. -/
theorem pl_energy (hf : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖f x‖^2) = ∫ ξ, ‖𝓕 f ξ‖^2 := by
  rw [pl_square h2.coeFn_toLp, pl_square (spec_agrees hf h2), Lp.norm_fourier_eq]

end YongLi
