module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Interaction

@[expose] public section

/-!
# Optimizing the smearing radius

For a positive gap D, use radius h = t D / (4 L), where 0 < t < 2.
The support condition is geometric and is needed when realizing the Green
and energy identities. The minimization itself is a scalar inequality.
-/

namespace Neumann

/-- Scalar energy cost at the dimensionless smearing scale `t`. -/
noncomputable def radiusCost (L Q D t : ℝ) : ℝ :=
  (32*L/t + 3*Q*D) / (3-t)^2

/-- Dimensionless smearing scale selected by the stationary equation for `radiusCost`. -/
noncomputable def optScale (L Q D : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + Q*D/(4*L)))

theorem optScale_spec {L Q D : ℝ} (hL : 0 < L) (hQD : -2*L ≤ Q*D) :
    0 < optScale L Q D ∧ optScale L Q D < 2 ∧
    Q * D * (optScale L Q D)^2 = 16 * L * (1 - optScale L Q D) := by
  have hn : 0 < 1 + Q*D/(4*L) := by
    field_simp
    linarith
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have ht : 0 < 1 + Real.sqrt (1 + Q*D/(4*L)) := by positivity
  unfold optScale
  refine ⟨by positivity, (div_lt_iff₀ ht).mpr (by linarith), ?_⟩
  field_simp at hs2 ⊢
  linarith only [hs2]

theorem optScale_le_one {L Q D : ℝ} (hL : 0 < L) (hQD : 0 ≤ Q*D) :
    optScale L Q D ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1 + Q*D/(4*L)) := by
    apply Real.le_sqrt_of_sq_le
    linarith [div_nonneg hQD (by positivity : 0 ≤ 4*L)]
  unfold optScale
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem radiusCost_at_one (L Q D : ℝ) :
    radiusCost L Q D 1 = 8 * L + 3 / 4 * Q * D := by
  unfold radiusCost
  ring

theorem radiusCost_optimized {L Q D z : ℝ} (hz : 0 < z) (hz' : z < 2)
    (hstat : Q*D*z^2 = 16*L*(1-z)) :
    radiusCost L Q D z = 16*L / (z^2 * (3-z)) := by
  have h3 : 0 < 3-z := by linarith
  unfold radiusCost
  field_simp
  linarith only [hstat]

/-- Factorization of the excess at an arbitrary admissible radius. -/
theorem radiusCost_difference {L Q D z t : ℝ} (hz : 0 < z) (hz' : z < 2)
    (hstat : Q*D*z^2 = 16*L*(1-z)) (ht : 0 < t) (ht' : t < 2) :
    radiusCost L Q D t - radiusCost L Q D z =
      16*L*(t-z)^2*(6-t-2*z) / (t*z^2*(3-t)^2*(3-z)) := by
  have h3 : 0 < 3-z := by linarith
  have h3' : 0 < 3-t := by linarith
  rw [radiusCost_optimized hz hz' hstat]
  unfold radiusCost
  field_simp
  linarith only [congrArg (fun r : ℝ => r * (t * (3-z))) hstat]

theorem radiusCost_min {L Q D t : ℝ} (hL : 0 < L) (hQD : -2*L ≤ Q*D)
    (ht : 0 < t) (ht' : t < 2) :
    radiusCost L Q D (optScale L Q D) ≤ radiusCost L Q D t := by
  obtain ⟨hz, hz', hstat⟩ := optScale_spec hL hQD
  rw [← sub_nonneg, radiusCost_difference hz hz' hstat ht ht']
  have h3 : 0 < 3 - optScale L Q D := by linarith
  have hn : 0 < 6 - t - 2 * optScale L Q D := by linarith
  positivity

theorem radiusCost_gain {L Q D z : ℝ} (hz : 0 < z) (hz' : z < 2)
    (hstat : Q*D*z^2 = 16*L*(1-z)) :
    (8*L + 3/4*Q*D) - radiusCost L Q D z =
      4*L*(z-1)^2*(5-2*z)/(z^2*(3-z)) := by
  rw [← radiusCost_at_one, radiusCost_difference hz hz' hstat zero_lt_one (by norm_num)]
  have h3 : 0 < 3-z := by linarith
  field_simp
  ring

theorem radiusCost_strict {L Q D : ℝ} (hL : 0 < L) (hQD : -2*L ≤ Q*D)
    (hne : Q*D ≠ 0) :
    radiusCost L Q D (optScale L Q D) < 8*L + 3/4*Q*D := by
  obtain ⟨hz, hz', hstat⟩ := optScale_spec hL hQD
  have hn : optScale L Q D - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hstat
    exact hne (by simpa using hstat)
  rw [← sub_pos, radiusCost_gain hz hz' hstat]
  have h3 : 0 < 3 - optScale L Q D := by linarith
  have h5 : 0 < 5 - 2 * optScale L Q D := by linarith
  positivity

theorem variable_two_point_energy {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {D L h Q A t : ℝ}
    (hD : 0 < D) (hh : 0 < h) (ht : 0 < t) (ht' : t < 2)
    (hscale : 4 * L * h = t * D)
    (havg : D - 4 * L * h / 3 ≤ A)
    (hgreen : inner ℝ u g = 3 * A)
    (henergy : ‖u‖ ^ 2 ≤ 8 / h + 3 * Q) :
    D ^ 3 ≤ radiusCost L Q D t * ‖g‖ ^ 2 := by
  have h3 : 0 < 3-t := by linarith
  have hcs : (3-t) * D ≤ ‖u‖ * ‖g‖ := by
    apply le_trans _ (abs_real_inner_le_norm u g)
    rw [hgreen]
    apply le_trans _ (le_abs_self _)
    linarith
  have he : D*(8/h) = 32*L/t := by
    field_simp
    linarith
  unfold radiusCost
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (3-t)^2)]
  calc
    _ = D * ((3-t) * D)^2 := by ring
    _ ≤ D * (‖u‖ * ‖g‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcs 2) hD.le
    _ = D * (‖u‖^2 * ‖g‖^2) := by rw [mul_pow]
    _ ≤ D * ((8/h + 3 * Q) * ‖g‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right henergy (sq_nonneg _)) hD.le
    _ = _ := by rw [← mul_assoc, mul_add, he]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two-charge comparison for arbitrary scale, assuming the Green identities
at the selected support radius h. -/
theorem variable_comparison {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {v w : E} {B b h L x y t : ℝ} (F G : ℝ → ℝ)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hh : 0 < h) (hL : 0 < L) (ht : 0 < t) (ht' : t < 2)
    (hscale : 4 * L * h = t * (x - y))
    (hd : x - y ≤ L * dist v w)
    (hf : ContinuousOn F (Set.Icc 0 h)) (hg : ContinuousOn G (Set.Icc 0 h))
    (hf' : ∀ s ∈ Set.Icc 0 h, |F s - x| ≤ L * s)
    (hg' : ∀ s ∈ Set.Icc 0 h, |G s - y| ≤ L * s)
    (hgreen : inner ℝ u g = 3 * ((∫ s in (0 : ℝ)..h, radialDensity h s * F s) -
      (∫ s in (0 : ℝ)..h, radialDensity h s * G s)))
    (henergy : ‖u‖ ^ 2 = 3 * interaction B h v w) :
    (x-y)^3 ≤ radiusCost L (offset B b) (x-y) t * ‖g‖^2 := by
  have hD : 0 < x - y := pos_of_mul_pos_right (by rw [← hscale]; positivity) ht.le
  have hsep : 2*h ≤ dist v w := by
    apply le_of_mul_le_mul_left _ hL
    linarith [mul_lt_mul_of_pos_right ht' hD]
  apply variable_two_point_energy u g hD hh ht ht' hscale
    (radial_average_pair hh F G hf hg hf' hg') hgreen
  rw [henergy]
  calc
    _ ≤ 3 * (8 / (3*h) + offset B b) :=
      mul_le_mul_of_nonneg_left (interaction_le hb hbB hv hw hh hsep) (by norm_num)
    _ = _ := by field_simp

private theorem correctionCost_lower {B θ : ℝ} (hB : 0 < B) (hθ : 0 ≤ θ) (ht : θ < 1) :
    6*θ / B ≤ correctionCost B θ := by
  have hn : 0 < 1-θ := by linarith
  have hp : 0 < 1+θ := by positivity
  have hl := Real.log_le_sub_one_of_pos hn
  have hu := Real.log_nonneg (show 1 ≤ 1+θ by linarith)
  have hr : 2*θ ≤ θ/(1-θ) + θ/(1+θ) := by
    field_simp
    nlinarith [pow_nonneg hθ 3]
  unfold correctionCost
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB]
  linarith

theorem offset_nonneg_large {B b : ℝ} (hb : 0 < b) (hbB : b < B)
    (hlarge : 3*B ≤ 5*b) : 0 ≤ offset B b := by
  have hB := hb.trans hbB
  have hθ : b^2/B^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  unfold offset
  apply sub_nonneg.mpr
  apply le_trans _ (correctionCost_lower hB (by positivity) hθ)
  field_simp
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 3*B) hlarge 3
  nlinarith [pow_pos hb 3]

theorem offset_gap_lower {B b L D : ℝ} (hb : 0 < b) (hbB : b < B)
    (hD : 0 < D) (hd : D ≤ 2*b*L) : -2*L ≤ offset B b * D := by
  have hB := hb.trans hbB
  have hθ : b^2/B^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hp := correctionCost_nonneg hB (by positivity) hθ
  have hu : 1/b * D ≤ 2*L := by field_simp; linarith
  unfold offset
  linarith only [hu, mul_nonneg hp hD.le]

/-- Optimization preserves the strict support condition even for negative offsets. -/
theorem optScale_support {B b L D : ℝ} (hb : 0 < b) (hbB : b < B) (hL : 0 < L)
    (hD : 0 < D) (hd : D ≤ 2*b*L) (hs : D/(4*L) < B-b) :
    optScale L (offset B b) D * (D/(4*L)) < B-b := by
  rcases le_or_gt (3*B) (5*b) with hlarge | hsmall
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (optScale_le_one hL (mul_nonneg (offset_nonneg_large hb hbB hlarge) hD.le))) hs
  have hlo := offset_gap_lower hb hbB hD hd
  have hsqrt : 2/3 ≤ Real.sqrt (1 + offset B b * D / (4*L)) := by
    apply Real.le_sqrt_of_sq_le
    field_simp
    linarith
  have hz : optScale L (offset B b) D ≤ 6/5 := by
    unfold optScale
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hr : D/(4*L) ≤ b/2 := by field_simp; linarith
  calc
    _ ≤ (6/5) * (b/2) := mul_le_mul hz hr (by positivity) (by norm_num)
    _ < _ := by linarith

/-- The optimal choice fits in the ball and yields the minimized coefficient
under the same analytic inputs at this choice of smearing radius. -/
theorem optimized_comparison {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {v w : E} {B b h L x y : ℝ} (F G : ℝ → ℝ)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hD : 0 < x - y) (hL : 0 < L) (hd : x - y ≤ L * dist v w)
    (hs : (x-y)/(4*L) < B-b)
    (hscale : h = optScale L (offset B b) (x-y) * ((x-y)/(4*L)))
    (hf : ContinuousOn F (Set.Icc 0 h)) (hg : ContinuousOn G (Set.Icc 0 h))
    (hf' : ∀ s ∈ Set.Icc 0 h, |F s - x| ≤ L * s)
    (hg' : ∀ s ∈ Set.Icc 0 h, |G s - y| ≤ L * s)
    (hgreen : inner ℝ u g = 3 * ((∫ s in (0 : ℝ)..h, radialDensity h s * F s) -
      (∫ s in (0 : ℝ)..h, radialDensity h s * G s)))
    (henergy : ‖u‖ ^ 2 = 3 * interaction B h v w) :
    let z := optScale L (offset B b) (x-y)
    h < B-b ∧ (x-y)^3 ≤ 16*L / (z^2 * (3-z)) * ‖g‖^2 := by
  have hdist : dist v w ≤ 2 * b := by
    rw [dist_eq_norm]
    linarith [norm_sub_le v w]
  have hbound : x-y ≤ 2*b*L := by
    linarith only [hd, mul_le_mul_of_nonneg_left hdist hL.le]
  obtain ⟨hz, hz', hstat⟩ := optScale_spec hL (offset_gap_lower hb hbB hD hbound)
  have hh : 0 < h := by rw [hscale]; positivity
  have hr : 4*L*h = optScale L (offset B b) (x-y) * (x-y) := by
    rw [hscale]
    field_simp
  constructor
  · rw [hscale]
    exact optScale_support hb hbB hL hD hbound hs
  · rw [← radiusCost_optimized hz hz' hstat]
    exact variable_comparison u g F G hb hbB hv hw hh hL hz hz' hr hd hf hg hf' hg' hgreen henergy

end Neumann
