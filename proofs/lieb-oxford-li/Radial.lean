module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The radial law for a smeared Coulomb charge

The radial density is always integrated on `[0,h]`. We compute the angular integral in
the cosine of the polar angle and then the radial integrals. The identification
of these coordinates with surface measure in three dimensions is external.
-/

open MeasureTheory
open scoped Interval
namespace Neumann

/-- Density with respect to radius, not volume. -/
noncomputable def radialDensity (h s : ℝ) : ℝ := 2 * s / h ^ 2

theorem radialDensity_continuous (h : ℝ) : Continuous (radialDensity h) := by
  unfold radialDensity
  fun_prop

theorem radialDensity_nonneg (h : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radialDensity h s := by
  unfold radialDensity
  positivity

theorem radial_mass_to (h t : ℝ) :
    (∫ s in (0 : ℝ)..t, radialDensity h s) = t ^ 2 / h ^ 2 := by
  unfold radialDensity
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem radial_mass {h : ℝ} (hh : 0 < h) :
    (∫ s in (0 : ℝ)..h, radialDensity h s) = 1 := by
  rw [radial_mass_to, div_self (by positivity : h ^ 2 ≠ 0)]

theorem radial_mean {h : ℝ} (hh : 0 < h) :
    (∫ s in (0 : ℝ)..h, radialDensity h s * s) = 2 * h / 3 := by
  calc
    _ = ∫ s in (0 : ℝ)..h, 2 * s ^ 2 / h ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s _
      unfold radialDensity
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      field_simp

/-- The interior Newton potential after spherical averaging, including the center. -/
theorem radial_potential {h t : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    (∫ s in (0 : ℝ)..h, radialDensity h s / max s t) = (2 * h - t) / h ^ 2 := by
  have leftEq : Set.EqOn (fun s => radialDensity h s / max s t)
      (fun s => radialDensity h s / t) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    simp only [max_eq_right hs.2]
  have rightEq : Set.EqOn (fun s => radialDensity h s / max s t)
      (fun _ => 2 / h ^ 2) (Set.uIoc t h) := by
    rw [Set.uIoc_of_le hth]
    intro s hs
    have hs0 : 0 < s := ht.trans_lt hs.1
    simp only [max_eq_left hs.1.le, radialDensity]
    field_simp
  have leftInt : IntervalIntegrable (fun s => radialDensity h s / max s t) volume 0 t := by
    apply IntervalIntegrable.congr (leftEq.symm.mono Set.uIoc_subset_uIcc)
    exact ((radialDensity_continuous h).div_const _).intervalIntegrable _ _
  have rightInt : IntervalIntegrable (fun s => radialDensity h s / max s t) volume t h :=
    IntervalIntegrable.congr rightEq.symm (continuous_const.intervalIntegrable _ _)
  have rightVal := intervalIntegral.integral_congr_ae (μ := volume)
    (Filter.Eventually.of_forall fun s hs => rightEq hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals leftInt rightInt,
    intervalIntegral.integral_congr leftEq, intervalIntegral.integral_div, radial_mass_to,
    rightVal, intervalIntegral.integral_const, smul_eq_mul]
  rcases ht.eq_or_lt with rfl | ht'
  · ring
  · field_simp
    ring

/-- Exterior Newton potential of the radial probability measure. -/
theorem radial_potential_outside {h t : ℝ} (hh : 0 < h) (hht : h ≤ t) :
    (∫ s in (0 : ℝ)..h, radialDensity h s / max s t) = 1 / t := by
  calc
    _ = ∫ s in (0 : ℝ)..h, radialDensity h s / t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hh.le]
      intro s hs
      simp only [max_eq_right (hs.2.trans hht)]
    _ = _ := by rw [intervalIntegral.integral_div, radial_mass hh]

/-- Newton self-interaction of a single radial smear, with no factor of one-half. -/
theorem radial_self_interaction {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..h, radialDensity h t *
      (∫ s in (0 : ℝ)..h, radialDensity h s / max s t)) = 4 / (3 * h) := by
  have hc := radialDensity_continuous h
  calc
    _ = ∫ t in (0 : ℝ)..h,
        (radialDensity h t * (2 * h) - radialDensity h t * t) / h ^ 2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hh.le]
      intro t ht
      simp only [radial_potential ht.1 ht.2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (f := fun t => radialDensity h t * (2 * h)) (g := fun t => radialDensity h t * t)
        ((hc.mul continuous_const).intervalIntegrable _ _)
        ((hc.mul continuous_id').intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, radial_mass hh, radial_mean hh]
      field_simp
      ring

/-- If the value on each shell differs from the center by at most `L * s`,
then smearing the center costs at most `2 * L * h / 3`. -/
theorem radial_average_error {h L a : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 h))
    (hlip : ∀ s ∈ Set.Icc 0 h, |f s - a| ≤ L * s) :
    |(∫ s in (0 : ℝ)..h, radialDensity h s * f s) - a| ≤ 2 * L * h / 3 := by
  have hd := radialDensity_continuous h
  have hc' : ContinuousOn f (Set.uIcc 0 h) := by rwa [Set.uIcc_of_le hh.le]
  have hs : (∫ s in (0 : ℝ)..h, radialDensity h s * (f s - a)) =
      (∫ s in (0 : ℝ)..h, radialDensity h s * f s) - a := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      (f := fun t => radialDensity h t * f t) (g := fun t => radialDensity h t * a)
      (hd.continuousOn.mul hc').intervalIntegrable
      ((hd.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, radial_mass hh, one_mul]
  rw [← hs]
  refine (intervalIntegral.abs_integral_le_integral_abs hh.le).trans ?_
  calc
    _ ≤ ∫ s in (0 : ℝ)..h, L * (radialDensity h s * s) := by
      refine intervalIntegral.integral_mono_on hh.le
        ((hd.continuousOn.mul (hc'.sub continuousOn_const)).abs.intervalIntegrable)
        ((continuous_const.mul (hd.mul continuous_id')).intervalIntegrable _ _) ?_
      intro s hs'
      have hd' := radialDensity_nonneg h hs'.1
      rw [abs_mul, abs_of_nonneg hd', mul_left_comm L]
      exact mul_le_mul_of_nonneg_left (hlip s hs') hd'
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, radial_mean hh]
      ring

private theorem integral_recip_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / Real.sqrt x) = 2 * (Real.sqrt b - Real.sqrt a) := by
  calc
    _ = ∫ x in a..b, x ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro x hx
      simp only [Real.sqrt_eq_rpow, Real.rpow_neg (ha.trans hx.1), one_div]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring

/-- Coulomb kernel averaged over the cosine of the polar angle.
The integral across the singular endpoint at `s=t>0` is included. -/
theorem angular_coulomb {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ u in (-1 : ℝ)..1, 1 / Real.sqrt (s^2 + t^2 - 2*s*t*u)) / 2 =
      1 / max s t := by
  rcases hs.eq_or_lt with he | hs'
  · subst s
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_mul, sub_zero,
      Real.sqrt_sq ht, max_eq_right ht, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rcases ht.eq_or_lt with he | ht'
  · subst t
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul, sub_zero,
      Real.sqrt_sq hs, max_eq_left hs, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_comp_sub_mul (fun x => 1 / Real.sqrt x)
    (show 2 * s * t ≠ 0 by positivity) (s^2 + t^2), smul_eq_mul,
    show s^2 + t^2 - 2*s*t*1 = (s-t)^2 by ring,
    show s^2 + t^2 - 2*s*t*(-1) = (s+t)^2 by ring,
    integral_recip_sqrt (sq_nonneg (s-t)) (by nlinarith [mul_pos hs' ht']),
    Real.sqrt_sq (add_nonneg hs ht), Real.sqrt_sq_eq_abs]
  rcases le_total s t with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp
    ring

/-- The angular and radial integrations giving the Newton self-interaction. -/
theorem angular_radial_self_interaction {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..h, radialDensity h t *
      (∫ s in (0 : ℝ)..h, radialDensity h s *
        ((∫ u in (-1 : ℝ)..1, 1 / Real.sqrt (s^2 + t^2 - 2*s*t*u)) / 2))) = 4 / (3*h) := by
  rw [← radial_self_interaction hh]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hh.le]
  intro t ht
  refine congrArg (radialDensity h t * ·) ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hh.le]
  intro s hs
  simp only [angular_coulomb hs.1 ht.1, mul_one_div]


/-- Potential of a radial charge at distance `t`, using the cosine of the polar angle. -/
noncomputable def shellNewton (h t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..h, radialDensity h s *
    ((∫ u in (-1 : ℝ)..1, 1 / Real.sqrt (s^2 + t^2 - 2*s*t*u)) / 2)

theorem shellNewton_eq {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    shellNewton h t = ∫ s in (0 : ℝ)..h, radialDensity h s / max s t := by
  unfold shellNewton
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hh.le]
  intro s hs
  simp only [angular_coulomb hs.1 ht, mul_one_div]

theorem shellNewton_outside {h t : ℝ} (hh : 0 < h) (hht : h ≤ t) :
    shellNewton h t = 1 / t :=
  (shellNewton_eq hh (hh.le.trans hht)).trans (radial_potential_outside hh hht)

/-- The mutual interaction of two smears whose centers are `d ≥ 2*h` apart.
The second polar coordinate system is taken about the other center. -/
theorem angular_radial_cross_interaction {h d : ℝ} (hh : 0 < h) (hd : 2*h ≤ d) :
    (∫ t in (0 : ℝ)..h, radialDensity h t *
      ((∫ u in (-1 : ℝ)..1, shellNewton h (Real.sqrt (t^2 + d^2 - 2*t*d*u))) / 2)) = 1 / d := by
  rw [← shellNewton_outside hh (show h ≤ d by linarith)]
  unfold shellNewton
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hh.le]
  intro t ht
  refine congrArg (radialDensity h t * ·) ?_
  refine congrArg (· / (2 : ℝ)) ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  intro u hu
  apply shellNewton_outside hh
  apply Real.le_sqrt_of_sq_le
  have hd' : 0 ≤ d := by linarith
  have hdt : h ≤ d - t := by linarith [ht.2]
  have hc := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg ht.1 hd')
  nlinarith [pow_le_pow_left₀ hh.le hdt 2]

/-- Simultaneous comparison of both radial averages with their center values. -/
theorem radial_average_pair {h L a b : ℝ} (hh : 0 < h) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 h)) (hg : ContinuousOn g (Set.Icc 0 h))
    (hfa : ∀ s ∈ Set.Icc 0 h, |f s - a| ≤ L * s)
    (hgb : ∀ s ∈ Set.Icc 0 h, |g s - b| ≤ L * s) :
    a - b - 4 * L * h / 3 ≤
      (∫ s in (0 : ℝ)..h, radialDensity h s * f s) -
      (∫ s in (0 : ℝ)..h, radialDensity h s * g s) := by
  linarith only [(abs_le.mp (radial_average_error hh f hf hfa)).1,
    (abs_le.mp (radial_average_error hh g hg hgb)).2]

end Neumann
