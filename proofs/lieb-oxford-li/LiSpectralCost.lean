module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSpectralFlat
public import LiMultiplierOscillation
public import LiJensenBase

@[expose] public section

/-!
# The integrated cost of a local density kernel

For the variance kernel, integration over space gives half the average jump between two
independent samples from a ball.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

variable {h : R3 → ℝ} {cap decay t : ℝ}

/-- Integrate the nonnegative part of the weighted kernel in space, scale and radius factor. -/
def weightedCost (K : (R3 → ℝ) → ℝ → ℝ → R3 → ℝ) (h : R3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioo (0:ℝ) (4/7), ∫⁻ t in Ioi (0:ℝ), ∫⁻ x,
    ENNReal.ofReal (K h a t x / t^5 * (1-a^4) / 2) ∂ν ∂volume ∂volume

/-- The spatial integral of the variance kernel is half the ball jump of the truncated
density. -/
theorem Kv_lintegral (hh : PositiveDensity h cap decay) (ht : 0 < t) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Kv h a t x) ∂ν) =
      ENNReal.ofReal (1/2*ballJump (flat h t) (a*t)) := by
  let v := fun p : R3 × R3 => (a*t) • (p.1-p.2)
  let d := fun (x : R3) (p : R3 × R3) =>
    (flat h t (x+(a*t) • p.1)-flat h t (x+(a*t) • p.2))^2
  have hc : Continuous (flat h t) := ((continuous_const.mul hh.smooth.continuous).min continuous_const)
  have hi (x : R3) : Integrable (d x) (disk.prod disk) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold d; fun_prop) ?_
    have hh' (y : R3) : flat h t y ∈ Icc (0:ℝ) 1 :=
      ⟨le_min (mul_nonneg (pow_nonneg ht.le _) (hh.pos _).le) zero_le_one,min_le_right _ _⟩
    filter_upwards with p
    unfold d
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_one₀ (abs_nonneg _)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hh' (x+(a*t) • p.1)).2,(hh' (x+(a*t) • p.2)).1],
      by linarith [(hh' (x+(a*t) • p.1)).1,(hh' (x+(a*t) • p.2)).2]⟩
  have he (x : R3) : ENNReal.ofReal (Kv h a t x) =
      ∫⁻ p, ENNReal.ofReal (1/2*d x p) ∂disk.prod disk := by
    change ENNReal.ofReal (1/2*∫ p, d x p ∂disk.prod disk) = _
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hi x).const_mul _)
      (ae_of_all _ fun _ => mul_nonneg (by norm_num) (sq_nonneg _))]
  obtain ⟨h1,h2⟩ := flat_lp hh ht
  rw [ballJump, ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((ball_jump h1 h2 (a*t)).1.const_mul _) (ae_of_all _ fun _ => mul_nonneg (by norm_num) (jump_nn _ _))]
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards with p
    rw [← jump_lintegral h2 _ (by norm_num : (0:ℝ) ≤ 1/2)]
    have : (ν).IsAddRightInvariant := by rw [Y.raw_space_eq]; infer_instance
    rw [← lintegral_add_right_eq_self
      (fun x => ENNReal.ofReal (1/2*(flat h t (x + v p)-flat h t x)^2)) ((a*t) • p.2)]
    simp only [d,v,smul_sub, show ∀ x : R3, x+(a*t) • p.2 + ((a*t) • p.1-(a*t) • p.2) =
      x+(a*t) • p.1 by intro x; abel]
  · unfold Function.uncurry d
    fun_prop

end YongLi
