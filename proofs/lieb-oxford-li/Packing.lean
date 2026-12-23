module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PackGlobal
public import PackLocalLoss

@[expose] public section

/-!
## The packing corollary

We first derive the inequality for ordinary volume and the rescaled
oscillation. The final statement is for the physical moving ball,
the actual gradient and the normalized volume used in the paper.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {r : V → ℝ} {t₀ b B e : ℝ}

/-- Normalized three-dimensional volume. -/
def packVolume : Measure V := ENNReal.ofReal (3/(4*Real.pi)) • volume

/-- Range of radii on the comparison ball divided by the radius at its center. -/
def relativeOsc (r : V → ℝ) (b : ℝ) (y : V) : ℝ :=
  (sSup (r '' closedBall y (b*r y)) - sInf (r '' closedBall y (b*r y))) / r y

theorem packOsc_physical (hr : Continuous r) (hr0 : ∀ z, 0 < r z)
    (hb : 0 < b) (y : V) : packOsc r b y = relativeOsc r b y := by
  rw [packOsc_eq (hr0 y), relativeOsc, sub_div]
  let S := closedBall y (b*r y)
  let f := fun z => r z / r y
  have hk : IsCompact S := isCompact_closedBall _ _
  have hn : S.Nonempty := nonempty_of_mem (mem_closedBall_self (mul_pos hb (hr0 y)).le)
  obtain ⟨v, hv, hveq, hmin⟩ := hk.exists_sInf_image_eq_and_le hn hr.continuousOn
  obtain ⟨w, hw, hweq, hmax⟩ := hk.exists_sSup_image_eq_and_ge hn hr.continuousOn
  have hm : IsLeast (f '' S) (r v / r y) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact div_le_div_of_nonneg_right (hmin z hz) (hr0 y).le
  have hM : IsGreatest (f '' S) (r w / r y) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact div_le_div_of_nonneg_right (hmax z hz) (hr0 y).le
  change sSup (f '' S) - sInf (f '' S) = sSup (r '' S) / r y - sInf (r '' S) / r y
  rw [hm.csInf_eq, hM.csSup_eq, hweq, hveq]

theorem packDensity_grad (r : V → ℝ) (x : V) :
    ‖gradient (fun z => (r z)⁻¹) x‖ ^ 2 = packDensity r x := by
  simp [gradient, packDensity]

/-- The packing inequality follows from the two-point estimate. -/
theorem packing_volume (bound : PackBound b B) (hb : 0 < b) (hk : 0 ≤ offset B b)
    (ht₀ : 0 < t₀) (hte : t₀ < e) (he : e < 1) (hB : e/4 < B-b)
    (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + packDensity r z)) :
    (∫ y, packLoss r b t₀ e y) ≤ packF b B t₀ e * ∫ z, packDensity r z := by
  have hq : Integrable (fun z => ((r z)⁻¹)^4) := by
    have hc := hr.continuous
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((r z)⁻¹)^4)]
    exact le_add_of_nonneg_right (packDensity_nn r z)
  have hd : Integrable (packDensity r) := by
    have hm : Measurable (packDensity r) :=
      (measurable_fderiv ℝ (fun z => (r z)⁻¹)).norm.pow_const 2
    refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (packDensity_nn r z)]
    exact le_add_of_nonneg_left (by positivity)
  exact packing_tonelli hr.continuous.measurable hr0 hd (packDensity_nn r)
    (packLoss_integrable hr.continuous hr0 hb ht₀ hte.le he hq) (by linarith : 0 < B)
    (ht₀.trans hte).le he (packP_nn hk ht₀ hte.le he)
    (pack_pointwise bound hb hk hB hr hr0 hd ht₀ hte.le he)

/-- Section 5, with no packing, differentiability, or measurability hypotheses
beyond the stated integrability, positivity and Lipschitz assumptions. -/
theorem packing_of_two_point (bound : PackBound b B) (hb : 0 < b) (hk : 0 ≤ offset B b)
    (ht₀ : 0 < t₀) (hte : t₀ < e) (he : e < 1) (hB : e/4 < B-b)
    (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    (∫ y, ((1-t₀)^3 - packWeight e (relativeOsc r b y)) * ((r y)⁻¹)^4 ∂packVolume) ≤
      packF b B t₀ e * ∫ z, ‖gradient (fun u => (r u)⁻¹) z‖^2 ∂packVolume := by
  unfold packVolume at *
  have hn : ENNReal.ofReal (3 / (4 * Real.pi)) ≠ 0 := by positivity
  rw [integrable_smul_measure hn ENNReal.ofReal_ne_top] at hi
  simp only [packDensity_grad] at hi
  simp_rw [← packOsc_physical hr.continuous hr0 hb, packDensity_grad]
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, mul_left_comm (packF _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (packing_volume bound hb hk ht₀ hte he hB hr hr0 hi)
    ENNReal.toReal_nonneg

end Neumann
