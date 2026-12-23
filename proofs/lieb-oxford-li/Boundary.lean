module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import Correction
public import Radial

@[expose] public section

/-!
# Neumann correction on a radius

On the ray with direction ω, the parameters are p = ⟪ω,c⟫/B and q = ‖c‖²/B².
The Newton potential of a spherical smear outside its support is the first term
of `rayPotential`. We first prove the derivative formula for that exterior
representation and then transfer it to the angular and radial integrals.
-/

open MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Neumann

/-- Angular generating function on the boundary, continued along the ray. -/
noncomputable def rayKernel (p q t : ℝ) : ℝ :=
  1 / Real.sqrt (1 - 2*p*t + q*t^2)

/-- Exterior Newton term plus the correction in a ball of radius B. -/
noncomputable def rayPotential (B p q r : ℝ) : ℝ :=
  rayKernel p q (B/r) / r +
    (rayKernel p q (r/B) - 1 +
      ∫ s in (0 : ℝ)..1, (rayKernel p q (s * (r/B)) - 1) / s) / B

private theorem radicand_pos {p q t : ℝ} (hp : p^2 ≤ q) (hq : q < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - 2*p*t + q*t^2 := by
  have hpt : p*t < 1 := by
    have : p < 1 := by nlinarith
    rcases le_total p 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h ht.1) zero_lt_one
    · exact lt_of_le_of_lt (mul_le_of_le_one_right h ht.2) this
  nlinarith [sq_pos_of_pos (sub_pos.mpr hpt), mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg t)]

/-- The singularity at zero in the correction integral is removable. -/
theorem rayKernel_intervalIntegrable {p q : ℝ} (hp : p^2 ≤ q) (hq : q < 1) :
    IntervalIntegrable (fun t => (rayKernel p q t - 1) / t) volume 0 1 := by
  let D := fun (t : ℝ) => 1 - 2*p*t + q*t^2
  let G := fun t => (2*p - q*t) / (Real.sqrt (D t) * (1 + Real.sqrt (D t)))
  have hg : ContinuousOn G (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hd : Continuous D := by unfold D; fun_prop
    exact ContinuousOn.div (by fun_prop)
      (hd.sqrt.mul (continuous_const.add hd.sqrt)).continuousOn (by
        intro t ht
        have hs : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr (radicand_pos hp hq ht)
        positivity)
  apply IntervalIntegrable.congr _ hg.intervalIntegrable
  rw [uIoc_of_le zero_le_one]
  intro t ht
  have ht0 : t ≠ 0 := ht.1.ne'
  have hd : 0 < D t := radicand_pos hp hq ⟨ht.1.le, ht.2⟩
  have hs : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  change (2*p-q*t) / (Real.sqrt (D t) * (1 + Real.sqrt (D t))) =
    (1 / Real.sqrt (D t) - 1) / t
  field_simp
  unfold D at *
  nlinarith

/-- Change of scale in the integral of the image charge. -/
private theorem scaled_integral (g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (∫ s in (0 : ℝ)..1, (g (s*x) - 1) / s) =
      ∫ t in (0 : ℝ)..x, (g t - 1) / t := by
  let k := fun t => (g t - 1) / t
  calc
    _ = ∫ s in (0 : ℝ)..1, x * k (s*x) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [k]
      by_cases ht : t = 0
      · simp [ht]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right k hx]
      simp [smul_eq_mul, hx, k]

/-- Each exterior charge with its harmonic correction has the same normal derivative. -/
theorem rayPotential_hasDerivAt {B p q : ℝ} (hB : 0 < B)
    (hp : p^2 ≤ q) (hq : q < 1) :
    HasDerivAt (rayPotential B p q) (-1 / B^2) B := by
  have hB0 := hB.ne'
  have hD : 0 < 1 - 2*p*1 + q*1^2 := radicand_pos hp hq (right_mem_Icc.mpr zero_le_one)
  have hd : DifferentiableAt ℝ (rayKernel p q) 1 := by
    unfold rayKernel
    exact (differentiableAt_const _).div
      (DifferentiableAt.sqrt (by fun_prop) hD.ne') (Real.sqrt_pos.mpr hD).ne'
  have hmeas : StronglyMeasurable (fun t => (rayKernel p q t - 1) / t) := by
    unfold rayKernel
    exact Measurable.stronglyMeasurable (by fun_prop)
  have hI := intervalIntegral.integral_hasDerivAt_right
    (rayKernel_intervalIntegrable hp hq) hmeas.stronglyMeasurableAtFilter
    ((hd.continuousAt.sub continuousAt_const).div (continuousAt_id' 1) one_ne_zero)
  have hX := (hasDerivAt_const B B).fun_div (hasDerivAt_id' B) hB0
  have hY := (hasDerivAt_id' B).div_const B
  have he : 1 = B/B := (div_self hB0).symm
  have hN := (hd.hasDerivAt.comp_of_eq B hX he).fun_div (hasDerivAt_id' B) hB0
  have hH := (((hd.hasDerivAt.comp_of_eq B hY he).sub_const 1).fun_add
    (hI.comp_of_eq B hY he)).div_const B
  have h := hN.fun_add hH
  simp only [Function.comp_apply, div_self hB0] at h
  convert! h.congr_of_eventuallyEq (f₁ := rayPotential B p q) ?_ using 1
  · field_simp
    ring
  · filter_upwards [eventually_ne_nhds hB0] with r hr
    unfold rayPotential
    rw [scaled_integral _ (div_ne_zero hr hB0)]

/-- Cancellation of the outer normal derivative for two opposite charges. -/
theorem rayPair_hasDerivAt {B p q p' q' : ℝ} (hB : 0 < B)
    (hp : p^2 ≤ q) (hq : q < 1) (hp' : p'^2 ≤ q') (hq' : q' < 1) :
    HasDerivAt (fun r => rayPotential B p q r - rayPotential B p' q' r) 0 B := by
  simpa only [sub_self] using
    (rayPotential_hasDerivAt hB hp hq).fun_sub (rayPotential_hasDerivAt hB hp' hq')

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : ℝ} {ω v w c : E}

/-- Newton term plus the Neumann correction outside the support of one smear. -/
noncomputable def exteriorPotential (B : ℝ) (c x : E) : ℝ :=
  1 / ‖x - c‖ + regKernel B x c

theorem exteriorPotential_ray (hB : 0 < B) (hω : ‖ω‖ = 1) (c : E) {r : ℝ} (hr : 0 < r) :
    exteriorPotential B c (r • ω) =
    rayPotential B (⟪ω,c⟫_ℝ / B) (‖c‖^2 / B^2) r := by
  have h (s : ℝ) : regProfile (⟪r • ω,c⟫_ℝ / B^2) (‖r • ω‖ * ‖c‖ / B^2) s =
      rayKernel (⟪ω,c⟫_ℝ / B) (‖c‖^2 / B^2) (s * (r/B)) := by
    unfold regProfile rayKernel
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le, hω]
    congr 2
    field_simp
  have hN : rayKernel (⟪ω,c⟫_ℝ / B) (‖c‖^2 / B^2) (B/r) / r =
      1 / ‖r • ω - c‖ := by
    have hD : 1 - 2*(⟪ω,c⟫_ℝ / B)*(B/r) + (‖c‖^2 / B^2)*(B/r)^2 =
        ‖r • ω - c‖^2 / r^2 := by
      rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le, hω]
      field_simp
    unfold rayKernel
    rw [hD, Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq hr.le, Real.sqrt_sq (norm_nonneg _),
      div_div_eq_mul_div, one_mul, div_right_comm, div_self hr.ne']
  unfold exteriorPotential regKernel regValue regQuotient rayPotential
  simp only [h, hN, one_mul]

/-- The derivative with respect to distance along any unit ray at the boundary. -/
theorem exteriorPotential_hasDerivAt (hB : 0 < B) (hω : ‖ω‖ = 1) (hc : ‖c‖ < B) :
    HasDerivAt (fun r : ℝ => exteriorPotential B c (r • ω)) (-1 / B^2) B := by
  have hp : (⟪ω,c⟫_ℝ / B)^2 ≤ ‖c‖^2 / B^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sq_le_sq.mpr
    simpa [hω] using abs_real_inner_le_norm ω c
  have hq : ‖c‖^2 / B^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg c]
  apply (rayPotential_hasDerivAt hB hp hq).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hB] with r hr
  exact exteriorPotential_ray hB hω c hr

/-- The common-ball Neumann condition for the explicit exterior pair potential. -/
theorem exteriorPair_hasDerivAt (hB : 0 < B) (hω : ‖ω‖ = 1)
    (hv : ‖v‖ < B) (hw : ‖w‖ < B) :
    HasDerivAt (fun r : ℝ =>
      exteriorPotential B v (r • ω) - exteriorPotential B w (r • ω)) 0 B := by
  simpa only [sub_self] using (exteriorPotential_hasDerivAt hB hω hv).fun_sub
    (exteriorPotential_hasDerivAt hB hω hw)

/-- The corrected potential of a smeared charge, using the polar-angle representation. -/
noncomputable def smearedPotential (B h : ℝ) (c x : E) : ℝ :=
  shellNewton h ‖x - c‖ + regKernel B x c

theorem smearedPotential_hasDerivAt {h : ℝ} (hω : ‖ω‖ = 1)
    (hh : 0 < h) (hc : ‖c‖ + h < B) :
    HasDerivAt (fun r : ℝ => smearedPotential B h c (r • ω)) (-1 / B^2) B := by
  have hcB : ‖c‖ < B := by linarith
  have hB := (norm_nonneg c).trans_lt hcB
  apply (exteriorPotential_hasDerivAt hB hω hcB).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hc] with r hr
  have hr0 : 0 ≤ r := by linarith [norm_nonneg c]
  have hdist : h ≤ ‖r • ω - c‖ := by
    have hn := norm_sub_norm_le (r • ω) c
    rw [norm_smul, Real.norm_of_nonneg hr0, hω] at hn
    linarith
  unfold smearedPotential exteriorPotential
  rw [shellNewton_outside hh hdist]

/-- The two smear radii may differ. Both supports must lie strictly inside the ball. -/
theorem smearedPair_hasDerivAt {h k : ℝ} (hω : ‖ω‖ = 1)
    (hh : 0 < h) (hk : 0 < k) (hv : ‖v‖ + h < B) (hw : ‖w‖ + k < B) :
    HasDerivAt (fun r : ℝ =>
      smearedPotential B h v (r • ω) - smearedPotential B k w (r • ω)) 0 B := by
  simpa only [sub_self] using (smearedPotential_hasDerivAt hω hh hv).fun_sub
    (smearedPotential_hasDerivAt hω hk hw)

end Geometry

section MeanImage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B h : ℝ} {x c : E}

/-- Direction from the averaging center to a scaled image pole (zero if c = 0). -/
noncomputable def imageAxis (B s : ℝ) (x c : E) : E :=
  c - (s * ‖c‖^2 / B^2) • x

/-- Denominator in the image term along the ray through `x` for a pole at `c`. -/
noncomputable def imageScale (B s : ℝ) (x c : E) : ℝ :=
  Real.sqrt (1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2)

theorem imageAxis_norm (B s : ℝ) (x c : E) :
    ‖imageAxis B s x c‖ = ‖c‖ * imageScale B s x c := by
  have h : ‖imageAxis B s x c‖^2 = ‖c‖^2 *
      (1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2) := by
    unfold imageAxis
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x c,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  unfold imageScale
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
    congrArg Real.sqrt h

/-- If u is the cosine with the image axis, the profile at x+t·ω has
exactly the scalar form used by the polar integral. -/
theorem regProfile_image {ω : E} {s t u : ℝ} (hs : 0 ≤ s) (hω : ‖ω‖ = 1)
    (hu : ⟪ω, imageAxis B s x c⟫_ℝ = ‖imageAxis B s x c‖ * u) :
    regProfile (⟪x + t • ω,c⟫_ℝ / B^2) (‖x + t • ω‖ * ‖c‖ / B^2) s =
      1 / Real.sqrt ((t*s*‖c‖/B^2)^2 + (imageScale B s x c)^2 -
        2*(t*s*‖c‖/B^2)*(imageScale B s x c)*u) := by
  have hd : 0 ≤ 1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2 := by
    have hq := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        ((le_abs_self _).trans (abs_real_inner_le_norm x c)) (sq_nonneg B)) hs
    nlinarith [sq_nonneg (1 - s*(‖x‖*‖c‖/B^2))]
  have hsq : imageScale B s x c ^ 2 =
      1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2 := Real.sq_sqrt hd
  rw [imageAxis_norm] at hu
  unfold imageAxis at hu
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm x ω] at hu
  unfold regProfile
  congr 2
  rw [hsq, inner_add_left, real_inner_smul_left, mul_pow, div_pow, mul_pow,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hω, mul_pow, sq_abs]
  linear_combination -2*t*s/B^2 * hu

/-- Mean of one image term at a charged ball around x. The polar axis
is taken separately for each s. The dimensionless displacement of a point
on the averaging sphere is t*s*‖c‖/B². -/
noncomputable def imageMean (B h : ℝ) (x c : E) (s : ℝ) : ℝ :=
  let d := Real.sqrt (1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2)
  ∫ t in (0 : ℝ)..h, radialDensity h t *
    ((∫ u in (-1 : ℝ)..1, 1 / Real.sqrt ((t*s*‖c‖/B^2)^2 + d^2 -
      2*(t*s*‖c‖/B^2)*d*u)) / 2)

theorem imageMean_eq (hh : 0 < h) (hx : ‖x‖ + h < B) (hc : ‖c‖ < B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    imageMean B h x c s = regProfile (⟪x,c⟫_ℝ/B^2) (‖x‖*‖c‖/B^2) s := by
  have hB := (norm_nonneg c).trans_lt hc
  let d := Real.sqrt (1 - 2*s*(⟪x,c⟫_ℝ/B^2) + (s*(‖x‖*‖c‖/B^2))^2)
  have hs0 := hs.1
  have hd : 1 - s*(‖x‖*‖c‖/B^2) ≤ d := by
    apply Real.le_sqrt_of_sq_le
    have hp := div_le_div_of_nonneg_right
      ((le_abs_self _).trans (abs_real_inner_le_norm x c)) (sq_nonneg B)
    linarith only [mul_le_mul_of_nonneg_left hp hs0,
      show (1 - s*(‖x‖*‖c‖/B^2))^2 = 1 - 2*s*(‖x‖*‖c‖/B^2) +
        (s*(‖x‖*‖c‖/B^2))^2 by ring]
  have hrad : h*s*‖c‖/B^2 ≤ d := by
    apply le_trans _ hd
    have h1 : (‖x‖ + h)*s*‖c‖ ≤ B^2 := by
      rw [sq]
      exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hs.2).trans hx.le)
        hc.le (norm_nonneg _) hB.le
    field_simp
    linarith
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  unfold imageMean
  calc
    _ = ∫ t in (0 : ℝ)..h, radialDensity h t * (1 / d) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh.le]
      intro t ht
      have ht0 := ht.1
      have htd : t*s*‖c‖/B^2 ≤ d := by
        apply le_trans _ hrad
        gcongr
        exact ht.2
      dsimp only
      rw [angular_coulomb (by positivity : 0 ≤ t*s*‖c‖/B^2) hd0, max_eq_right htd]
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, radial_mass hh, one_mul]
      rfl

/-- Average the correction term by term, keeping the image parameter outermost. -/
noncomputable def regMean (B h : ℝ) (x c : E) : ℝ :=
  (imageMean B h x c 1 - 1 + ∫ s in (0 : ℝ)..1, (imageMean B h x c s - 1) / s) / B

theorem regMean_eq (hh : 0 < h) (hx : ‖x‖ + h < B) (hc : ‖c‖ < B) :
    regMean B h x c = regKernel B x c := by
  have hi : (∫ s in (0 : ℝ)..1, (imageMean B h x c s - 1) / s) =
      ∫ s in (0 : ℝ)..1, regQuotient (⟪x,c⟫_ℝ/B^2) (‖x‖*‖c‖/B^2) s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [imageMean_eq hh hx hc hs, regQuotient]
  unfold regMean regKernel regValue
  rw [hi, imageMean_eq hh hx hc (right_mem_Icc.mpr zero_le_one)]

end MeanImage

end Neumann
