module
-- mk1over137-source · ORCID https://orcid.org/0009-0008-0270-2045
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Boundary
public import GreenBase
public import Slope

public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# Euclidean volume representation of the spread charges

`rho` is 4π times the probability density with respect to ordinary
three-dimensional volume. In particular, -ΔP_h = rho h c in the weak sense.
-/

open MeasureTheory Metric Real Set
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- Radial charge density supported in the ball of radius `h` around `c`. -/
def rho (h : ℝ) (c x : V₃) : ℝ :=
  (ball c h).indicator (fun x => 2 / (h^2 * ‖x-c‖)) x

/-- Average of the test function against the radial charge, normalized by `4π`. -/
def avg (h : ℝ) (c : V₃) (f : V₃ → ℝ) : ℝ :=
  (1 / (4*Real.pi)) * ∫ x, rho h c x * f x

theorem norm_inv_integrableOn_ball (B : ℝ) (c : V₃) :
    IntegrableOn (fun x => ‖x-c‖⁻¹) (ball c B) := by
  have hz : IntegrableOn (fun x : V₃ => ‖x‖⁻¹) (ball (0:V₃) B) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => t⁻¹)]
    simp only [finrank_euclideanSpace_fin, show (3:ℕ)-1 = 2 by norm_num, smul_eq_mul]
    have heq : EqOn (fun y : ℝ => y^2 * y⁻¹) (fun y => y) (Ioo 0 B) := by
      intro y hy
      have hy0 := hy.1
      field_simp
    rw [integrableOn_congr_fun heq measurableSet_Ioo]
    exact (continuous_id'.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : (ball c B).indicator (fun x => ‖x-c‖⁻¹) =
      (fun x => (ball (0:V₃) B).indicator (fun z => ‖z‖⁻¹) (x-c)) := by
    ext x
    simp [indicator, mem_ball, dist_eq_norm]
  rw [← integrable_indicator_iff measurableSet_ball, he]
  exact (hz.integrable_indicator measurableSet_ball).comp_sub_right c

theorem norm_sub_inv_integrableOn (B : ℝ) (c : V₃) :
    IntegrableOn (fun x => ‖x-c‖⁻¹) (ball 0 B) := by
  apply (norm_inv_integrableOn_ball (B + ‖c‖) c).mono_set
  intro x hx
  rw [mem_ball, dist_eq_norm]
  exact (norm_sub_le x c).trans_lt (add_lt_add_left (mem_ball_zero_iff.mp hx) _)

theorem rho_nonneg (h : ℝ) (c x : V₃) : 0 ≤ rho h c x := by
  unfold rho indicator
  split <;> positivity

theorem rho_integrable (h : ℝ) (c : V₃) : Integrable (rho h c) := by
  have heq : rho h c = (ball c h).indicator (fun x => (2/h^2) * ‖x-c‖⁻¹) := by
    ext x
    simp only [rho, div_eq_mul_inv, mul_inv_rev, indicator]
    split <;> ring
  rw [heq, integrable_indicator_iff measurableSet_ball]
  exact (norm_inv_integrableOn_ball h c).const_mul _

theorem rho_mul_integrable {h : ℝ} {c : V₃} {f : V₃ → ℝ}
    (hf : ContinuousOn f (closedBall c h)) : Integrable (fun x => rho h c x * f x) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall c h).exists_bound_of_continuousOn hf
  have hs : Function.support (fun x => rho h c x * f x) ⊆ closedBall c h := by
    intro x hx
    apply ball_subset_closedBall
    contrapose hx
    simp only [Function.mem_support, rho, indicator_of_notMem hx, zero_mul, ne_eq, not_not]
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  simp_rw [mul_comm (rho h c _) (f _)]
  apply ((rho_integrable h c).integrableOn).bdd_mul
      (hf.aestronglyMeasurable measurableSet_closedBall) (c := K)
  exact (ae_restrict_iff' measurableSet_closedBall).mpr (.of_forall hK)

theorem avg_radial {h : ℝ} (hh : 0 < h) (c : V₃) (f : ℝ → ℝ) :
    avg h c (fun x => f ‖x-c‖) = ∫ s in (0:ℝ)..h, radialDensity h s * f s := by
  let p := (Iio h).indicator (fun t : ℝ => 2 / (h^2 * t) * f t)
  have heq : (fun x => rho h c x * f ‖x-c‖) = (fun x => p ‖x-c‖) := by
    ext x
    simp [rho, indicator, mem_ball, dist_eq_norm, p]
  have he (t : ℝ) : t^2 * p t =
      (Iio h).indicator (fun z => radialDensity h z * f z) t := by
    by_cases hth : t ∈ Iio h
    · rw [indicator_of_mem hth]
      unfold p
      rw [indicator_of_mem hth]
      unfold radialDensity
      by_cases ht : t = 0
      · simp [ht]
      field_simp
    · simp [p,hth]
  unfold avg
  rw [heq, integral_sub_right_eq_self (fun x : V₃ => p ‖x‖) c,
    integral_fun_norm_addHaar (volume : Measure V₃) p]
  simp only [finrank_euclideanSpace_fin, show (3:ℕ)-1 = 2 by norm_num, smul_eq_mul,
    nsmul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 by norm_num), he]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
  norm_num
  field_simp

theorem avg_const {h : ℝ} (hh : 0 < h) (c : V₃) (a : ℝ) :
    avg h c (fun _ => a) = a := by
  rw [avg_radial hh c (fun _ => a), intervalIntegral.integral_mul_const, radial_mass hh, one_mul]

theorem rho_mass {h : ℝ} (hh : 0 < h) (c : V₃) :
    (∫ x, rho h c x) = 4*π := by
  have hm := avg_const hh c 1
  simp only [avg, mul_one] at hm
  field_simp at hm
  exact hm

theorem avg_norm {h : ℝ} (hh : 0 < h) (c : V₃) :
    avg h c (fun x => ‖x-c‖) = 2*h/3 := by
  rw [avg_radial hh c (fun t => t), radial_mean hh]

theorem avg_congr {h : ℝ} {c : V₃} {f g : V₃ → ℝ}
    (heq : Set.EqOn f g (ball c h)) : avg h c f = avg h c g := by
  unfold avg
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball c h
  · rw [heq hx]
  · simp [rho, indicator_of_notMem hx]

theorem avg_sub {h : ℝ} {c : V₃} {f g : V₃ → ℝ}
    (hf : ContinuousOn f (closedBall c h)) (hg : ContinuousOn g (closedBall c h)) :
    avg h c (fun x => f x - g x) = avg h c f - avg h c g := by
  unfold avg
  simp_rw [mul_sub]
  rw [integral_sub (rho_mul_integrable hf) (rho_mul_integrable hg), mul_sub]

theorem avg_add {h : ℝ} {c : V₃} {f g : V₃ → ℝ}
    (hf : ContinuousOn f (closedBall c h)) (hg : ContinuousOn g (closedBall c h)) :
    avg h c (fun x => f x + g x) = avg h c f + avg h c g := by
  unfold avg
  simp_rw [mul_add]
  rw [integral_add (rho_mul_integrable hf) (rho_mul_integrable hg), mul_add]

theorem avg_const_mul (h : ℝ) (c : V₃) (a : ℝ) (f : V₃ → ℝ) :
    avg h c (fun x => a * f x) = a * avg h c f := by
  unfold avg
  simp_rw [mul_left_comm (rho h c _) a]
  rw [integral_const_mul, mul_left_comm]

theorem avg_abs_le {h : ℝ} {c : V₃} {f g : V₃ → ℝ}
    (hf : ContinuousOn f (closedBall c h)) (hg : ContinuousOn g (closedBall c h))
    (hfg : ∀ x ∈ ball c h, |f x| ≤ g x) : |avg h c f| ≤ avg h c g := by
  unfold avg
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / (4*π) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (rho_mul_integrable hf).abs (rho_mul_integrable hg)
  intro x
  change |rho h c x * f x| ≤ rho h c x * g x
  rw [abs_mul, abs_of_nonneg (rho_nonneg h c x)]
  by_cases hx : x ∈ ball c h
  · exact mul_le_mul_of_nonneg_left (hfg x hx) (rho_nonneg h c x)
  · simp [rho, indicator_of_notMem hx]

theorem avg_lip {h L : ℝ} {c : V₃} {f : V₃ → ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (closedBall c h))
    (hL : ∀ x ∈ ball c h, |f x - f c| ≤ L * ‖x-c‖) :
    |avg h c f - f c| ≤ 2*L*h/3 := by
  have hle := avg_abs_le (hf.sub continuousOn_const)
    (show ContinuousOn (fun x => L * ‖x-c‖) (closedBall c h) by fun_prop) hL
  change |avg h c (fun x => f x - f c)| ≤ avg h c (fun x => L * ‖x-c‖) at hle
  rw [avg_sub hf continuousOn_const, avg_const hh, avg_const_mul, avg_norm hh] at hle
  exact hle.trans_eq (by ring)

theorem avg_shellNewton {h k : ℝ} (hk : 0 < k) (hkh : k ≤ h) (c : V₃) :
    avg h c (fun x => shellNewton k ‖x-c‖) = 2/h - 2*k/(3*h^2) := by
  have hh := hk.trans_le hkh
  rw [avg_radial hh c (shellNewton k)]
  let p := fun t => radialDensity h t * shellNewton k t
  let q := fun t : ℝ => (2*t*(2*k-t))/(h^2*k^2)
  have he1 : EqOn p q (uIcc 0 k) := by
    rw [uIcc_of_le hk.le]
    intro s hs
    unfold p q
    rw [shellNewton_inside hk hs.1 hs.2, radialDensity]
    ring
  have he2 : EqOn p (fun _ => 2 / h^2) (uIcc k h) := by
    rw [uIcc_of_le hkh]
    intro s hs
    have hs0 := hk.trans_le hs.1
    unfold p
    rw [shellNewton_outside hk hs.1, radialDensity]
    field_simp
  have hq : Continuous q := by unfold q; fun_prop
  have hp1 : IntervalIntegrable p volume 0 k :=
    IntervalIntegrable.congr (he1.symm.mono Set.uIoc_subset_uIcc) (hq.intervalIntegrable _ _)
  have hp2 : IntervalIntegrable p volume k h :=
    IntervalIntegrable.congr (he2.symm.mono Set.uIoc_subset_uIcc)
      (continuous_const.intervalIntegrable _ _)
  change (∫ s in (0:ℝ)..h, p s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hp1 hp2,
    intervalIntegral.integral_congr he1, intervalIntegral.integral_congr he2,
    intervalIntegral.integral_const, smul_eq_mul]
  have heq : q = fun s : ℝ => (4*k*s - 2*s^2)/(h^2*k^2) := by
    ext s
    unfold q
    ring
  rw [heq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by exact (continuous_const.mul continuous_id').intervalIntegrable _ _)
      (by exact (continuous_const.mul (continuous_id'.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  field_simp
  ring

end Neumann
