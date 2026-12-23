-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothScale

@[expose] public section

/-! # Symmetric form of the heat operator

Pair the forward and backward Gaussian increments after rescaling the time
step to a fixed Gaussian. The integrability argument allows Lipschitz data
with linear growth and any continuous compactly supported test.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory
open scoped NNReal

variable {n : ℕ} {K : ℝ≥0} {t : ℝ} {f φ : Space n → ℝ}

/-- Rescale the increment to a Gaussian of variance two. -/
private theorem rescale_heat_difference (hf : LipschitzWith K f) (ht : 0 < t)
    (x : Space n) :
    f x - heatAverage (t ^ 2) f x =
      ∫ z : Space n, heatDensity n 1 ‖z‖ * (f x - f (x + t • z)) := by
  let H := fun z : Space n => heatDensity n (t ^ 2) ‖z‖ * (f x - f (x - z))
  have ht' := sq_pos_of_pos ht
  have hi : f x - heatAverage (t ^ 2) f x = ∫ z, H z := by
    unfold H
    simp_rw [mul_sub]
    rw [integral_sub ((heatDensity_integrable n ht').mul_const _) (heatAverage_integrable ht' hf x),
      integral_mul_const, heatDensity_mass n ht', one_mul, heatAverage_translate]
  have hs (z : Space n) : heatDensity n 1 ‖z‖ * (f x - f (x + t • z)) =
      t ^ Module.finrank ℝ (Space n) * H (-(t • z)) := by
    rw [← scaled_density ht]
    unfold H
    rw [norm_neg, sub_neg_eq_add]
    ring
  simp_rw [hs]
  rw [hi, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun z => H (-z)) t (hR := ht.le), integral_neg_eq_self, smul_eq_mul]
  field_simp

/-- One oriented contribution to the test pairing. -/
private def directed (t : ℝ) (φ f : Space n → ℝ) (z x : Space n) : ℝ :=
  φ x * ((f x - f (x + t • z)) / t ^ 2)

/-- The first Gaussian moment controls the oriented pairing before cancellation. -/
private theorem directed_int (hf : LipschitzWith K f) (hφ : Integrable φ) (t : ℝ) :
    Integrable (fun p : Space n × Space n =>
      heatDensity n 1 ‖p.2‖ * directed t φ f p.2 p.1) (volume.prod volume) := by
  have hi : Integrable (fun z : Space n => heatDensity n 1 ‖z‖ * ‖z‖) := by
    simpa only [zero_sub, norm_neg] using
      heatAverage_integrable one_pos lipschitzWith_one_norm (0 : Space n)
  have hm : Continuous (fun p : Space n × Space n =>
      heatDensity n 1 ‖p.2‖ * ((f p.1 - f (p.1 + t • p.2)) / t ^ 2)) := by
    have h := hf.continuous
    unfold heatDensity
    fun_prop
  refine (hφ.norm.mul_prod ((hi.mul_const ((K : ℝ) * ‖t‖)).div_const (t ^ 2))).mono' ?_ ?_
  · simp only [directed, mul_left_comm (heatDensity n 1 _)]
    exact hφ.1.comp_fst.mul hm.aestronglyMeasurable
  filter_upwards with p
  have hb := hf.dist_le_mul p.1 (p.1 + t • p.2)
  rw [dist_eq_norm, dist_self_add_right, norm_smul] at hb
  have hp := heatDensity_nonneg n one_pos ‖p.2‖
  rw [directed, norm_mul, norm_mul, norm_div, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hb (sq_nonneg t)) (norm_nonneg _)) hp).trans_eq ?_
  ring

/-- Reverse the second increment by translating the starting point. -/
private theorem directed_pair (hf : LipschitzWith K f) (hφ : Integrable φ)
    (t : ℝ) (z : Space n) :
    (∫ x, directed t φ f z x) + (∫ x, directed t φ f (-z) x) =
      ∫ x, ((φ (x + t • z) - φ x) / t) * ((f (x + t • z) - f x) / t) := by
  have hi (v : Space n) : Integrable (directed t φ f v) := by
    have h := hf.continuous
    have hc : Continuous (fun x => (f x - f (x + t • v)) / t ^ 2) := by fun_prop
    apply hφ.mul_bdd hc.aestronglyMeasurable (c := (K : ℝ) * ‖t • v‖ / ‖t ^ 2‖)
    filter_upwards with x
    rw [norm_div, ← dist_eq_norm]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simpa only [dist_self_add_right] using hf.dist_le_mul x (x + t • v)
  rw [← integral_add_right_eq_self (directed t φ f (-z)) (t • z),
    ← integral_add (hi z) ((hi (-z)).comp_add_right _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [directed, directed, smul_neg, add_neg_cancel_right]
  ring

/-- Test the heat difference against an integrable weight by pairing opposite
increments. Both differences on the right have the same spatial step. -/
theorem heat_symmetric (hf : LipschitzWith K f) (hφ : Integrable φ) (ht : 0 < t) :
    2 * (∫ x, φ x * ((f x - heatAverage (t ^ 2) f x) / t ^ 2)) =
      ∫ z : Space n, heatDensity n 1 ‖z‖ *
        ∫ x, ((φ (x + t • z) - φ x) / t) * ((f (x + t • z) - f x) / t) := by
  let F := fun x z : Space n => heatDensity n 1 ‖z‖ * directed t φ f z x
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := directed_int hf hφ t
  let G := fun z => ∫ x, F x z
  have hg : Integrable G := hi.integral_prod_right
  have he : (∫ x, φ x * ((f x - heatAverage (t ^ 2) f x) / t ^ 2)) = ∫ z, G z := by
    refine Eq.trans ?_ (integral_integral_swap hi)
    apply integral_congr_ae
    filter_upwards with x
    rw [rescale_heat_difference hf ht, ← integral_div, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold F directed
    ring
  rw [he, two_mul]
  refine Eq.trans (congrArg ((∫ z, G z) + ·) (integral_neg_eq_self G volume).symm) ?_
  rw [← integral_add hg hg.comp_neg]
  apply integral_congr_ae
  filter_upwards with z
  unfold G F
  rw [norm_neg, integral_const_mul, integral_const_mul, ← mul_add, directed_pair hf hφ]

end Weighted
