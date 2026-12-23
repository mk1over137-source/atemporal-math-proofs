module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import GreenDomain

@[expose] public section

/-!
# Cancellation of the flux through a ball

Shrink the boundary layer of a clipped vector field and pass to the limit in the integral.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B M t : ℝ} {W : V₃ → V₃} {g : V₃ → ℝ}

lemma cap_meas (B t : ℝ) : Measurable (capB B t) := by
  unfold capB
  fun_prop

theorem cap_integral_zero (hB : 0 < B) (ht : 0 < t) (hw : Controlled B W M g) :
    (∫ x in ball (0:V₃) B, fluxDiv (capField B t W) x) = 0 := by
  let S := ball (0 : V₃) B
  let T := ball (0 : V₃) (B+1)
  have hmi : Integrable (S.indicator (fun _ => M)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hi : Integrable (capField B t W) := by
    refine hmi.mono' ((cap_meas B t).smul hw.meas).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,capField,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ capB B t x from le_max_left ..)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one
        (min_le_left ..))).trans (hw.bdd x (mem_ball_zero_iff.mp hx).le)
    · rw [indicator_of_notMem hx,capField,cap_zero hB ht (le_of_not_gt (mt mem_ball_zero_iff.mpr hx))]
      simp
  have hi' : Integrable (T.indicator (fun z => S.indicator g z + 2*B*t⁻¹*M + M)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    have hfin : volume T ≠ ⊤ := measure_ball_lt_top.ne
    exact (((hw.ig.integrable_indicator measurableSet_ball).integrableOn).add
      (integrableOn_const hfin)).add (integrableOn_const hfin)
  have hzero := compact_flux_zero hi hi' (capField_lip hB ht hw) (cap_diff hB ht hw)
  rw [← hzero, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [off_sphere 0 B] with x hx
  rw [sub_zero] at hx
  rcases lt_or_gt_of_ne hx with h|h
  · exact indicator_of_mem (mem_ball_zero_iff.mpr h) _
  · rw [indicator_of_notMem (mt mem_ball_zero_iff.mp h.not_gt)]
    unfold fluxDiv
    rw [(cap_zero_near (W := W) hB ht h).fderiv_eq]
    simp

lemma cap_div_bound (hB : 0 < B) (ht : 0 < t) (hw : Controlled B W M g)
    (hn : ∀ x, ‖x‖ = B → ⟪x,W x⟫_ℝ = 0) :
    ∀ᵐ x ∂volume.restrict (ball (0:V₃) B),
      ‖fluxDiv (capField B t W) x‖ ≤ |fluxDiv W x| + 2 * g x := by
  filter_upwards [hw.diff, hw.lip, ae_restrict_of_ae (cap_split_ae B t),
    ae_restrict_mem measurableSet_ball] with x hd hl hs hx
  have hgn := hl.1
  rcases lt_or_gt_of_ne hs with hc | hc
  · have hxB := mem_ball_zero_iff.mp hx
    have hder := cap_deriv_inner hB ht hxB hc
    unfold capField
    rw [fluxDiv_smul hder.differentiableAt hd,hder.fderiv,smul_apply,smul_eq_mul,
      innerSL_apply_apply,Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ capB B t x from le_max_left ..)]
      exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left ..))
    · have hh := normal_control hB hxB hgn hl.2 hn
      rw [abs_mul, abs_mul, abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num),
        abs_of_pos (inv_pos.mpr ht)]
      have h' : |⟪x,W x⟫_ℝ| ≤ t*g x := hh.trans (mul_le_mul_of_nonneg_right hc.le hgn)
      calc
        _ ≤ 2 * t⁻¹ * (t*g x) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by field_simp
  · unfold fluxDiv
    rw [(cap_one_near (W := W) ht hc).fderiv_eq, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (by positivity)

theorem ball_flux_zero (hB : 0 < B) (hw : Controlled B W M g)
    (hint : IntegrableOn (fluxDiv W) (ball 0 B))
    (hn : ∀ x, ‖x‖ = B → ⟪x,W x⟫_ℝ = 0) :
    (∫ x in ball (0:V₃) B, fluxDiv W x) = 0 := by
  have lim : Tendsto (fun t => ∫ x in ball (0:V₃) B, fluxDiv (capField B t W) x)
      (𝓝[>] 0) (𝓝 (∫ x in ball (0:V₃) B, fluxDiv W x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |fluxDiv W x| + 2*g x)
      (.of_forall fun t => (measurable_fluxDiv _).aestronglyMeasurable)
      ?_ (hint.abs.add (hw.ig.const_mul _)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact cap_div_bound hB ht hw hn
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' := mem_ball_zero_iff.mp hx
      have hp : 0 < B^2-‖x‖^2 := by nlinarith [norm_nonneg x]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hp] with t ht
      unfold fluxDiv
      rw [(cap_one_near (W := W) ht.1 ht.2).fderiv_eq]
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (cap_integral_zero hB ht hw).symm

end Neumann
