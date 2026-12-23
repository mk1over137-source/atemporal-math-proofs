-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedGaussPolar

@[expose] public section

/-! # Integration of a directional derivative on a ball

Apply Lipschitz integration by parts to a radial cutoff that falls linearly
across a thin shell. The two exceptional spheres are null sets.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {K : ℝ≥0} {R h : ℝ} {x p v : Space n} {g : Space n → ℝ}

/-- A cutoff equal to one on the ball, decreasing to zero over width h. -/
private def ballCutoff (p : Space n) (R h : ℝ) (x : Space n) : ℝ :=
  min 1 (max 0 ((R + h - dist x p) / h))

/-- The reciprocal shell width bounds the slope. -/
private theorem ballCutoff_lip (p : Space n) (R h : ℝ) :
    LipschitzWith ‖h⁻¹‖₊ (ballCutoff p R h) := by
  unfold ballCutoff
  apply LipschitzWith.const_min
  apply LipschitzWith.const_max
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div, coe_nnNorm,
    Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le y x p |>.trans_eq (dist_comm _ _))
    (abs_nonneg _)

/-- The part of the cutoff inside the radius. -/
private theorem ballCutoff_inner (hh : 0 < h) (hx : dist x p ≤ R) :
    ballCutoff p R h x = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_div_iff₀ hh, one_mul]
  linarith only [hx]

/-- The part of the cutoff outside the shell. -/
private theorem ballCutoff_outer (hh : 0 < h) (hx : R + h ≤ dist x p) :
    ballCutoff p R h x = 0 := by
  rw [ballCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le),
    min_eq_right zero_le_one]

/-- In the open shell, differentiate the distance along the negative test direction. -/
private theorem ballCutoff_deriv (hR : 0 < R) (hh : 0 < h) (p v : Space n)
    (hx : ‖x‖ ∈ Ioo R (R + h)) :
    lineDeriv ℝ (ballCutoff p R h) (p + x) (-v) = (⟪x, v⟫_ℝ / ‖x‖) / h := by
  have hn := hR.trans hx.1
  have ht := ((hasDerivAt_id' (0 : ℝ)).smul_const (-v)).const_add x
  have hd := ht.norm_sq.sqrt (by simpa only [zero_smul, add_zero] using (sq_pos_of_pos hn).ne')
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, one_smul, inner_neg_right] at hd
  have he : HasDerivAt (fun t : ℝ => (R + h - ‖x + t • (-v)‖) / h)
      ((⟪x, v⟫_ℝ / ‖x‖) / h) 0 := by
    refine ((hd.const_sub (R + h)).div_const h).congr_deriv ?_
    field_simp
  apply HasLineDerivAt.lineDeriv
  apply he.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => ‖x + t • (-v)‖) := by fun_prop
  have hx' : ‖x + (0 : ℝ) • (-v)‖ ∈ Ioo R (R + h) := by simpa using hx
  filter_upwards [(hc.tendsto 0).eventually (isOpen_Ioo.mem_nhds hx')] with t ht
  change ‖x + t • (-v)‖ ∈ Ioo R (R + h) at ht
  rw [ballCutoff, add_assoc, dist_self_add_left,
    max_eq_right (div_nonneg (sub_nonneg.mpr ht.2.le) hh.le), min_eq_right]
  rw [div_le_iff₀ hh, one_mul]
  linarith only [ht.1]

/-- At all other radii the cutoff is locally constant. -/
private theorem ballCutoff_flat (hh : 0 < h) (p v : Space n)
    (hx : ‖x‖ < R ∨ R + h < ‖x‖) :
    lineDeriv ℝ (ballCutoff p R h) (p + x) (-v) = 0 := by
  have hc : Continuous (fun t : ℝ => dist (p + x + t • (-v)) p) := by fun_prop
  apply HasLineDerivAt.lineDeriv
  rcases hx with hx | hx
  · apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    have h : dist (p + x + (0 : ℝ) • (-v)) p < R := by simpa [dist_self_add_left] using hx
    filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h)] with t ht
    exact ballCutoff_inner hh (le_of_lt ht)
  · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    have h : R + h < dist (p + x + (0 : ℝ) • (-v)) p := by simpa [dist_self_add_left] using hx
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds h)] with t ht
    exact ballCutoff_outer hh (le_of_lt ht)

/-- The radial derivative may be taken away from the bounding spheres. -/
private theorem avoid_radius (p : Space n) (hR : 0 < R) : ∀ᵐ x, dist x p ≠ R := by
  rw [ae_iff]
  simpa only [not_not, sphere] using volume.addHaar_sphere_of_ne_zero p hR.ne'

/-- Integration by parts against the Lipschitz cutoff leaves only the open shell. -/
private theorem cutoff_shell (hg : LipschitzWith K g) (hR : 0 < R) (hh : 0 < h)
    (p v : Space n) :
    (∫ x, fderiv ℝ g x v * ballCutoff p R h x) =
      (∫ y in {y : Space n | ‖y‖ ∈ Ioo R (R + h)}, g (p + y) * (⟪y, v⟫_ℝ / ‖y‖)) / h := by
  have hc : HasCompactSupport (ballCutoff p R h) := by
    apply HasCompactSupport.intro (isCompact_closedBall p (R + h))
    exact fun x hx => ballCutoff_outer hh (le_of_not_ge (mt mem_closedBall.mpr hx))
  have hi := hg.integral_lineDeriv_mul_eq (μ := volume) (ballCutoff_lip p R h) hc v
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  let s := {y : Space n | ‖y‖ ∈ Ioo R (R + h)}
  have hs : MeasurableSet s := continuous_norm.measurable measurableSet_Ioo
  rw [← integral_add_left_eq_self _ p, ← integral_indicator hs, ← integral_div]
  apply integral_congr_ae
  filter_upwards [avoid_radius (0 : Space n) hR, avoid_radius (0 : Space n) (add_pos hR hh)]
    with y hy hy'
  rw [dist_zero_right] at hy hy'
  by_cases hx : y ∈ s
  · rw [ballCutoff_deriv hR hh p v hx, indicator_of_mem hx]
    ring
  · have ho : ‖y‖ < R ∨ R + h < ‖y‖ := by
      exact or_iff_not_imp_left.mpr fun h => (hy'.lt_or_gt).resolve_left
        (fun h' => hx ⟨lt_of_le_of_ne (not_lt.mp h) hy.symm, h'⟩)
    rw [ballCutoff_flat hh p v ho, indicator_of_notMem hx, zero_mul, zero_div]

/-- The left pairing converges by a fixed integrable bound on a slightly larger ball. -/
private theorem cutoff_limit (hg : LipschitzWith K g) (hR : 0 < R) (p v : Space n) :
    Tendsto (fun h => ∫ x, fderiv ℝ g x v * ballCutoff p R h x) (𝓝[>] 0)
      (𝓝 (∫ x in ball p R, fderiv ℝ g x v)) := by
  let s := closedBall p (R + 1)
  have hi : Integrable (s.indicator (fun _ => (K : ℝ) * ‖v‖)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards with h
    have hm : Measurable (fun x => fderiv ℝ g x v) :=
      (ContinuousLinearMap.measurable_apply v).comp (measurable_fderiv ℝ g)
    exact (hm.mul (ballCutoff_lip p R h).continuous.measurable).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg
        (show 0 ≤ ballCutoff p R h x from le_min zero_le_one (le_max_left ..))]
      exact (mul_le_of_le_one_right (norm_nonneg _) (min_le_left ..)).trans
        ((fderiv ℝ g x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hg) _)
    · have h' := le_of_not_ge (mt mem_closedBall.mpr hx)
      rw [indicator_of_notMem hx, ballCutoff_outer hh.1 ((add_le_add_right hh.2 R).trans h'),
        mul_zero, norm_zero]
  · filter_upwards [avoid_radius p hR] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with hx | hx
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [indicator_of_mem (mem_ball.mpr hx), ballCutoff_inner hh hx.le, mul_one]
    · filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hx)] with h hh
      rw [indicator_of_notMem (mt mem_ball.mp hx.not_gt), ballCutoff_outer hh.1
        (by linarith only [hh.2] : R + h ≤ dist x p), mul_zero]

/-- The integral of a directional derivative on the ball is the integral
of the trace multiplied by the corresponding component of the unit normal. -/
theorem ball_directional [Nontrivial (Space n)] (hg : LipschitzWith K g)
    (hR : 0 < R) (p v : Space n) :
    (∫ x in ball p R, fderiv ℝ g x v) = R ^ (n - 1) *
      ∫ w : sphere (0 : Space n) 1, g (p + R • (w : Space n)) * ⟪(w : Space n), v⟫_ℝ
        ∂volume.toSphere := by
  apply tendsto_nhds_unique_of_eventuallyEq (cutoff_limit hg hR p v)
    (shell_average_limit hg.continuous hR p v)
  filter_upwards [self_mem_nhdsWithin] with h hh using cutoff_shell hg hR hh p v

end Weighted
