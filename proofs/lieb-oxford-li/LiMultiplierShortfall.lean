module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierExcess
public import LiJensenIdentity

@[expose] public section

/-!
Bound the average of the clipped positive increment on a translated trial ball by the positive
directed oscillation at the base point.
-/

open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Positive difference between the clipped scaled density ratio and its reference level. -/
def short (h : R3 → ℝ) (x : R3) (θ : ℝ) (u : R3) :=
  max (min (θ^3*ratio h x u) 1 - θ^3) 0

/-- The clipped shortfall is continuous in the displacement for a positive density. -/
theorem short_cont (hh : PositiveDensity h cap decay) (x : R3) (θ : ℝ) :
    Continuous (short h x θ) := by
  have hm := (ratio_smooth hh x).continuous
  unfold short
  fun_prop

/-- Bound the squared shortfall by the positive oscillation integrand inside the scaled ball. -/
theorem short_le (hh : PositiveDensity h cap decay) (x u : R3) {θ : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (hu : ‖u‖ ≤ B*θ) :
    short h x θ u ^ 2 ≤ θ^6 * (B*θ) * dirWeight 1 B h x u := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  by_cases hz : u = 0
  · subst u
    rw [short,ratio_zero hh,mul_one,min_eq_left (pow_le_one₀ ht'.le ht.2),sub_self,max_self]
    unfold dirWeight
    simp
  have hp := norm_pos_iff.mpr hz
  have h1 : 1 ≤ θ^3*(B^3/‖u‖^3) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos hp 3),one_mul,mul_comm,← mul_pow]
    exact pow_le_pow_left₀ hp.le hu _
  have h2 := LiMass.shortfall (z:=ratio h x u) (by positivity) h1
  have h3 : short h x θ u ≤ θ^3*max (min (ratio h x u) (B^3/‖u‖^3)-1) 0 := by
    rw [short]
    refine max_le ?_ (by positivity)
    rw [show max (1 - θ^3*ratio h x u) 0 = 1 - min (θ^3*ratio h x u) 1 by
      rcases le_total (θ^3*ratio h x u) 1 with h|h
      · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]] at h2
    linarith only [h2]
  have h4 := pow_le_pow_left₀ (le_max_right _ _ : 0 ≤ short h x θ u) h3 2
  apply h4.trans
  rw [dirWeight, one_mul,mul_pow,← pow_mul,show 3*2 = (6:ℕ) by decide,← mul_div_assoc,le_div_iff₀ hp]
  generalize max _ (0:ℝ) = m
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ θ^6*m^2 by positivity)]

/-- Averaging the shortfall over a trial ball costs at most the positive amplitude times the
explicit scale factor. -/
theorem short_mean (hh : PositiveDensity h cap decay) (x : R3) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7))
    {y : R3} (hy : y ∈ ball (0:R3) ((B-a)*θ)) :
    (∫ z, short h x θ (y+(a*θ) • z) ∂disk) ≤
      θ^2*Real.sqrt (B/a^3)*positiveAmp h x := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hB : 0 < B := by norm_num [B]
  have hb : ball y (a*θ) ⊆ ball (0:R3) B := by
    intro u hu
    rw [mem_ball] at hu hy ⊢
    nlinarith only [hB,ht.2,hu,hy,dist_triangle u y 0]
  have hW := dirWeight_int hh x 1 hB.le
  have hc := short_cont hh x θ
  have hr : (∫ u in ball y (a*θ), short h x θ u ^ 2 ∂ν) ≤
      θ^6*(B*θ) * Pdir 1 B h x := by
    have hn : 0 ≤ᵐ[raw.space.restrict (ball (0:R3) B)] dirWeight 1 B h x :=
      ae_of_all _ fun u => div_nonneg (sq_nonneg _) (norm_nonneg _)
    have hi : (∫ u in ball y (a*θ), dirWeight 1 B h x u ∂ν) ≤ Pdir 1 B h x :=
      setIntegral_mono_set hW hn (Filter.Eventually.of_forall (fun _ hu => hb hu))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (local_integrable (hc.pow 2) _ _)
      ((hW.mono_set hb).const_mul _) measurableSet_ball ?_
    intro u hu
    apply short_le hh x u ht
    rw [mem_ball] at hu hy
    rw [← dist_zero_right]
    linarith only [hu,hy,dist_triangle u y 0]
  rw [disk_scale _ _ (show 0 < a*θ by positivity)] at hr
  let g (z : R3) := short h x θ (y+(a*θ) • z)
  have hg : Continuous g := by unfold g; fun_prop
  have hv : (∫ z, g z ∂disk)^2 ≤ ∫ z, (g z)^2 ∂disk := by
    apply sub_nonneg.mp
    rw [← disk_variance hg]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hw : (a*θ)^3 * (∫ z, g z ∂disk)^2 ≤ θ^6*(B*θ) * Pdir 1 B h x :=
    (mul_le_mul_of_nonneg_left hv (by positivity)).trans hr
  apply le_of_sq_le_sq _ (by unfold positiveAmp; positivity)
  rw [positiveAmp,mul_pow,mul_pow,Real.sq_sqrt (pdir_nn _ _ _ _),
    Real.sq_sqrt (by positivity)]
  change (∫ z, g z ∂disk)^2 ≤ _
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < θ^3 by positivity)
  unfold B at hw ⊢
  linarith only [hw]

end YongLi
