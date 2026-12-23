module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSites

@[expose] public section

/-! Recover the density estimate following Lemma 5 without the exact
first moment of the circumsphere. A single free tangent parameter suffices. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Squared shortfall of the capped density ratio, weighted by the Coulomb kernel. -/
def err (h : R3 → ℝ) (x u : R3) :=
  (max ((-1:ℝ)*(min (ratio h x u) ((5/4)^3/‖u‖^3) - 1)) 0)^2/‖u‖

/-- Tangent lower bound for the four-thirds power at one. -/
theorem tangent {z : ℝ} (hz : 0 ≤ z) :
    (4:ℝ)/3 * z - 1/3 ≤ z^(4/3:ℝ) := by
  let a := z^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hz _
  have h3 : a^3 = z := by
    unfold a
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have h4 : a^4 = z^(4/3:ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  rw [← h4]
  have hp := mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ 3*a^2 + 2*a + 1 by positivity)
  linarith only [hp,h3]

/-- Pointwise cost of replacing the density ratio by the unit reference on a truncated cell. -/
theorem scalar_cell {r z t : ℝ} (hr : 0 < r) (hb : r ≤ 5/4) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    t - t^2 ≤ t * z^(4/3:ℝ) +
       5/9 * ((max ((-1:ℝ)*(min z ((5/4)^3/r^3) - 1)) 0)^2/r) := by
  let d := max ((-1:ℝ)*(min z ((5/4)^3/r^3) - 1)) 0
  have h : 1-z ≤ d := by
    refine le_trans ?_ (le_max_left _ _)
    linarith only [min_le_left z ((5/4)^3/r^3)]
  have h₁ : 4/9 * d^2 ≤ 5/9 * (d^2/r) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg d)]
  change t-t^2 ≤ t * z^(4/3:ℝ) + 5/9 * (d^2/r)
  linarith only [h₁, sq_nonneg (t-2/3*d), mul_le_mul_of_nonneg_left h ht,
    mul_le_mul_of_nonneg_left (tangent hz) ht]

/-- The weighted shortfall is integrable on the ball of radius 5/4 around zero. -/
theorem err_integrable (hh : PositiveDensity h cap decay) (x : R3) :
    IntegrableOn (err h x) (ball (0:R3) (5/4)) ν := by
  have hd : IntegrableOn (fun u : R3 => ‖u‖⁻¹) (ball (0:R3) (5/4)) volume := by
    simpa using integrableOn_ball_inv_norm_sub (0:R3) 0 (5/4)
  unfold IntegrableOn at *
  rw [C0.Y.raw_space_eq,Measure.restrict_smul]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  have hm := hh.smooth.continuous.measurable
  refine hd.mono' (by apply Measurable.aestronglyMeasurable; unfold err ratio; fun_prop) (ae_of_all _ fun u => ?_)
  have hnn : 0 ≤ ratio h x u := div_nonneg (hh.pos _).le (hh.pos x).le
  have hm' : 0 ≤ min (ratio h x u) ((5/4)^3/‖u‖^3) := le_min hnn (by positivity)
  unfold err
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv _ ‖u‖]
  apply mul_le_of_le_one_left (by positivity)
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

/-- Choose a scalar trial to bound the volume term up to a square-root loss. -/
theorem recover {a C P : ℝ} (ha : a ≤ 1/0.78) (hc : 0 ≤ C) (hp : 0 ≤ P)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t-t^2)*a ≤ t*C + 5/9*P) :
    a - Real.sqrt (3*P) ≤ C := by
  by_cases hle : a ≤ C
  · linarith [Real.sqrt_nonneg (3*P)]
  let t := (39/100)*(a-C)
  have ht : 0 ≤ t := by unfold t; linarith
  have hu : t ≤ 1 := by unfold t; norm_num at ha; linarith
  have hh := h t ht hu
  have hs := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  have hc' : (a-C)^2 ≤ 3*P := by
    unfold t at hh hs
    norm_num at hs
    linarith only [hh,hs,hp]
  have hx := Real.le_sqrt (by linarith : 0 ≤ a-C) (by positivity : 0 ≤ 3*P)
  linarith only [hx.mpr hc']

end YongLi
