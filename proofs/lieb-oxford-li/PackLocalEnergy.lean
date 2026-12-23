module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PackLocal

@[expose] public section

/-!
## Derivative bound and energy under the physical change of variables

At a clipping endpoint the clipped function has a global extremum, hence its
total fderiv is zero (including Mathlib's convention off the differentiability
set). In the interior the derivative rescales by R² by the unrestricted
translation and dilation lemmas. The integral is therefore supported on the
band appearing in the Tonelli argument.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {r : V → ℝ} {a t b B e : ℝ} {x y : V}

theorem packDensity_nn (r : V → ℝ) (x : V) : 0 ≤ packDensity r x := sq_nonneg _

theorem packBand_measurable (hr : Continuous r) (y : V) (B e : ℝ) :
    MeasurableSet (packBand r y B e) :=
  (measurableSet_le ((measurable_id.sub_const y).norm) measurable_const).inter
    ((measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_le hr.measurable measurable_const))

private theorem clip_low {s : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (a+t)⁻¹ ≤ packClip a t s := by
  rw [packClip, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le
  · exact lt_min (ha.trans_le (le_max_right _ _)) (by linarith)
  · exact min_le_right _ _

private theorem clip_high {s : ℝ} (ha : 0 < a) (ht : 0 < t) :
    packClip a t s ≤ a⁻¹ := by
  exact (inv_le_inv₀ (by exact lt_min (ha.trans_le (le_max_right _ _)) (by linarith)) ha).mpr
    (le_min (le_max_right _ _) (by linarith))

theorem packTest_deriv_zero (ha : 0 < a) (ht : 0 < t)
    (hx : packRadius r y x ≤ a ∨ a+t ≤ packRadius r y x) :
    fderiv ℝ (packTest r y a t) x = 0 := by
  rcases hx with hx|hx
  · have he : packTest r y a t x = a⁻¹ := by
      rw [packTest, packClip, max_eq_right hx, min_eq_left (by linarith)]
    have hm : IsLocalMax (packTest r y a t) x := by
      exact Eventually.of_forall fun z => by rw [he]; exact clip_high ha ht
    exact hm.fderiv_eq_zero
  · have he : packTest r y a t x = (a+t)⁻¹ := by
      rw [packTest, packClip, min_eq_right (hx.trans (le_max_left _ _))]
    have hm : IsLocalMin (packTest r y a t) x := by
      exact Eventually.of_forall fun z => by rw [he]; exact clip_low ha ht
    exact hm.fderiv_eq_zero

theorem packTest_deriv_inner (hr : Continuous r) (hy : 0 < r y)
    (hx : a < packRadius r y x) (hx' : packRadius r y x < a+t) :
    ‖fderiv ℝ (packTest r y a t) x‖^2 =
      r y ^ 4 * packDensity r (y + r y • x) := by
  let q := fun z => (r z)⁻¹
  have hc : Continuous (packRadius r y) := by
    unfold packRadius
    fun_prop
  have hnear : packTest r y a t =ᶠ[𝓝 x] r y • (fun z => q (y + r y • z)) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx),
      hc.continuousAt.eventually (gt_mem_nhds hx')] with z hz hz'
    change a < packRadius r y z at hz
    change packRadius r y z < a+t at hz'
    rw [packTest, packClip_fix hz.le hz'.le, packRadius, inv_div, Pi.smul_apply, smul_eq_mul]
    exact div_eq_mul_inv _ _
  rw [hnear.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_comp_smul (f := fun z => q (y+z)), fderiv_comp_add_left, norm_smul, norm_smul,
    Real.norm_of_nonneg hy.le]
  change (r y * (r y * ‖fderiv ℝ q (y + r y • x)‖)) ^ 2 =
    r y ^ 4 * ‖fderiv ℝ q (y + r y • x)‖ ^ 2
  ring

theorem packTest_deriv_band (hr : Continuous r) (hy : 0 < r y)
    (ha : 0 < a) (ht : 0 < t) (ha1 : a ≤ 1) (h1 : 1 ≤ a+t) (hte : t ≤ e) (B : ℝ) (x : V) :
    (ball (0 : V) B).indicator (fun z => ‖fderiv ℝ (packTest r y a t) z‖ ^ 2) x ≤
    r y ^ 4 * (packBand r y B e).indicator (packDensity r) (y + r y • x) := by
  have hn := mul_nonneg (show 0 ≤ r y ^ 4 by positivity)
    (indicator_nonneg (s := packBand r y B e) (fun z _ => packDensity_nn r z) (y + r y • x))
  by_cases hxb : x ∈ ball (0 : V) B
  · rw [indicator_of_mem hxb]
    by_cases he : packRadius r y x ≤ a ∨ a+t ≤ packRadius r y x
    · simpa [packTest_deriv_zero ha ht he] using hn
    push Not at he
    rw [packTest_deriv_inner hr hy he.1 he.2]
    have hmem : y + r y • x ∈ packBand r y B e := by
      rw [mem_ball, dist_zero_right] at hxb
      refine ⟨?_, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hy.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hxb.le hy.le
      · apply (le_div_iff₀ hy).mp
        change 1-e ≤ packRadius r y x
        linarith [he.1]
      · apply (div_le_iff₀ hy).mp
        change packRadius r y x ≤ 1+e
        linarith [he.2]
    rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hxb]
    exact hn

theorem packTest_energy (hr : Continuous r) (hy : 0 < r y)
    (hd : Integrable (packDensity r))
    (ha : 0 < a) (ht : 0 < t) (ha1 : a ≤ 1) (h1 : 1 ≤ a+t) (hte : t ≤ e) (B : ℝ) :
    (∫ x in ball (0 : V) B, ‖fderiv ℝ (packTest r y a t) x‖ ^ 2) ≤
    r y * ∫ z in packBand r y B e, packDensity r z := by
  let G := (packBand r y B e).indicator (packDensity r)
  have hm := packBand_measurable hr y B e
  have hG : Integrable G := hd.indicator hm
  rw [← integral_indicator measurableSet_ball]
  refine le_trans (b := ∫ x : V, r y ^ 4 * G (y + r y • x)) ?_ ?_
  · apply integral_mono_of_nonneg
    · exact Eventually.of_forall (indicator_nonneg fun z _ => sq_nonneg _)
    · exact ((hG.comp_add_left y).comp_smul hy.ne').const_mul _
    · exact Eventually.of_forall (packTest_deriv_band hr hy ha ht ha1 h1 hte B)
  · rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => G (y+x))
      (r y) (hR := hy.le), finrank_euclideanSpace_fin,
      integral_add_left_eq_self, smul_eq_mul]
    unfold G
    rw [integral_indicator hm, ← mul_assoc]
    have cancel : r y ^ 4 * (r y ^ 3)⁻¹ = r y := by field_simp
    rw [cancel]

end Neumann
