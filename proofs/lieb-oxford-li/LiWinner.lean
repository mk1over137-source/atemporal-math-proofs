module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSites

@[expose] public section

/-!
# Residuals and winner cells

Where a closer site exists, a positive residual cannot win. At zeros of the residual
its gradient vanishes. Together these facts bound the gradient cost by the loss
outside the winner cell.
-/

open MeasureTheory Set
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.OneSided LiebOxford.Blueprint.T2

noncomputable section
namespace YongLi
variable {N : ℕ} {h : R3 → ℝ} {cap decay : ℝ}

/-- The site residual is nonnegative, including at the site itself. -/
theorem residual_nonneg (ht : TrialDensity h cap decay) (x y : R3) :
    0 ≤ siteResidual h x y := by
  by_cases hy : y = x
  · simp [siteResidual, hy]
  · exact (((T2.A.trial ht).2.1 x).2.2.1 y hy).2

/-- Both the background and gradient terms of the losing density are nonnegative. -/
theorem losingDensity_nonneg (ht : TrialDensity h cap decay) (X : Config N) (i : Fin N)
    (y : R3) : 0 ≤ losingDensity h X i y := by
  exact add_nonneg (mul_nonneg (((T2.B.pool_bounds ht).1 y).1) (residual_nonneg ht _ _))
    (mul_nonneg (by norm_num) (sq_nonneg _))

/-- The overlap loss outside the winner cell is nonnegative. -/
theorem L_nonneg (ht : TrialDensity h cap decay) (X : Config N) (i : Fin N) :
    0 ≤ L h X i :=
  integral_nonneg (losingDensity_nonneg ht X i)

/-- The radial factor in Li's formula, expressed using the Pálsson primitive. -/
theorem residual_eq {x y : R3} (hy : y ≠ x) :
    siteResidual h x y = (1 - primF bulkLaw (raw.M h y ‖x-y‖)) / ‖x-y‖ := by
  simp only [siteResidual, siteTrial, ite_eq_right hy, sitePot, T2.coulombKernel, Units.M, sub_div,
    one_div]

/-- At a fixed observation point, moving the pole closer strictly increases
the positive residual, until the pole itself is reached. -/
theorem residual_lt_of_closer (ht : TrialDensity h cap decay) {x z y : R3}
    (hy : y ≠ z) (hd : ‖z-y‖ < ‖x-y‖) (hp : 0 < siteResidual h x y) :
    siteResidual h x y < siteResidual h z y := by
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hx := hz.trans hd
  have hyx := (sub_ne_zero.mp (norm_pos_iff.mp hx)).symm
  have hF : MonotoneOn (primF bulkLaw) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    · intro t ht'
      exact (C0.Z.primF_bulk_hasDerivAt ht').continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun t ht' => (C0.Z.primF_bulk_hasDerivAt ht').differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht'
      rw [(C0.Z.primF_bulk_hasDerivAt ht').deriv]
      exact OneSided.S.bulkLaw_nonneg t
  obtain ⟨hm, hb, _⟩ := (C0.X.l4 ht.positive).1 y
  have hle := hF (hb.mapsTo hz).1 (hb.mapsTo hx).1 (hm hz hx hd).le
  rw [residual_eq hyx] at hp ⊢
  rw [residual_eq hy]
  exact (div_lt_div_of_pos_left (by simpa only [zero_mul] using (lt_div_iff₀ hx).mp hp)
    hz hd).trans_le (div_le_div_of_nonneg_right (sub_le_sub_left hle 1) hz.le)

/-- No tie convention or assumption about other poles is required. -/
theorem outside_winner_of_closer (ht : TrialDensity h cap decay) {X : Config N}
    {i j : Fin N} {y : R3} (hp : 0 < siteResidual h (X i) y)
    (hd : ‖X j-y‖ < ‖X i-y‖) : y ∉ winnerCell h X i := by
  rintro (hy | ⟨hn, hw, _⟩)
  · simp [siteResidual, hy] at hp
  · exact (hw j).not_gt (residual_lt_of_closer ht (hn j) hd hp)

/-- The open half-space past the bisector of two sites. -/
theorem outside_winner_of_bisector (ht : TrialDensity h cap decay) {X : Config N}
    {i j : Fin N} {y : R3} (hp : 0 < siteResidual h (X i) y)
    (hc : ‖X j-X i‖^2 / 2 < inner ℝ (X j-X i) (y-X i)) :
    y ∉ winnerCell h X i := by
  apply outside_winner_of_closer (j := j) ht hp
  have he := norm_sub_sq_real (X j-X i) (y-X i)
  rw [sub_sub_sub_cancel_right, norm_sub_rev y] at he
  nlinarith [norm_nonneg (X i-y), norm_nonneg (X j-y)]

open scoped Gradient Topology

/-- Away from its pole Pálsson's field is the derivative of the residual. -/
theorem residual_hasGradientAt (ht : TrialDensity h cap decay) {x y : R3} (hy : y ≠ x) :
    HasGradientAt (siteResidual h x) (siteResidualGradient h x y) y := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hc : HasGradientAt (T2.coulombKernel x) (coulombGradient x y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasDerivAt_inv hd.ne').comp_hasFDerivAt y
      (OneSided.S.hasFDerivAt_siteRadius hy.symm)).congr_fderiv ?_
    ext v
    change _ = inner ℝ (coulombGradient x y) v
    rw [coulombGradient, ite_eq_right hy, norm_sub_rev y x]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
    field_simp [hd.ne']
  have hs := ((((T2.A.trial ht).2.1 x).1.differentiable (by norm_num)) y).hasGradientAt
  rw [siteResidualGradient, ite_eq_right hy, hasGradientAt_iff_hasFDerivAt, map_sub]
  apply (hc.hasFDerivAt.sub hs.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({x} : Set R3)ᶜ from hy)] with z hz
  simp only [siteResidual, ite_eq_right (show z ≠ x from hz), Pi.sub_apply]

/-- The residual gradient vanishes wherever the residual does. -/
theorem residualGradient_zero (ht : TrialDensity h cap decay) {x y : R3}
    (hz : siteResidual h x y = 0) : siteResidualGradient h x y = 0 := by
  by_cases hy : y = x
  · simp [siteResidualGradient, hy]
  have hm : IsLocalMin (siteResidual h x) y :=
    Filter.Eventually.of_forall fun z => hz.le.trans (residual_nonneg ht x z)
  rw [← (residual_hasGradientAt ht hy).gradient, gradient, hm.fderiv_eq_zero, map_zero]

/-- Pointwise domination of Li's gradient integrand outside the ordinary
Voronoi cell, including zeros, ties for the maximum, and pole conventions. -/
theorem gradient_le_losing_of_closer (ht : TrialDensity h cap decay) {X : Config N}
    {i j : Fin N} {y : R3} (hd : ‖X j-y‖ < ‖X i-y‖) :
    (1/6) * ‖siteResidualGradient h (X i) y‖^2 ≤
      ((winnerCell h X i)ᶜ).indicator (losingDensity h X i) y := by
  rcases (residual_nonneg ht (X i) y).eq_or_lt with he | hp
  · rw [residualGradient_zero ht he.symm, norm_zero]
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact indicator_nonneg (fun z _ => losingDensity_nonneg ht X i z) y
  · rw [indicator_of_mem (show y ∈ (winnerCell h X i)ᶜ from
      outside_winner_of_closer ht hp hd)]
    exact le_add_of_nonneg_left (mul_nonneg ((T2.B.pool_bounds ht).1 y).1 hp.le)

end YongLi
