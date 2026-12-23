module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierFlat

@[expose] public section

/-! Exact radial substitution for the signed, clipped oscillation.
The endpoint t = 0 is omitted from the change of variables. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Below the local scale the clipped increment can be expressed using the capped density
ratio. -/
theorem flat_local (hh : PositiveDensity h cap decay) (x : R3) {t B : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hu : t ≤ scale h x) (ω : S) :
    flat h t (x + (B*t) • ω.val) - flat h t x =
      t^3 * h x * (min (ratio h x ((B*weight h x*t) • ω.val))
        (B^3 / ‖(B*weight h x*t) • ω.val‖^3) - 1) := by
  have hw := weight_pos hh x
  have hx := hh.pos x
  have hm : t^3*h x ≤ 1 := by
    rw [← weight_cube hh x, ← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [scale, ← one_div] at hu
    exact (le_div_iff₀ hw).mp hu
  have hb : 0 < B*weight h x*t := by positivity
  have hs : scale h x * (B*weight h x*t) = B*t := by
    unfold scale
    field_simp
  have h1 : ‖ω.val‖ = 1 := by simp
  rw [flat,flat,min_eq_left hm,mul_sub,mul_one,mul_min_of_nonneg _ _ (by positivity),
    ratio,smul_smul,hs,norm_smul,Real.norm_of_nonneg hb.le,h1,mul_one]
  rw [show t^3*h x * (h (x+(B*t) • ω.val) / h x) =
    t^3*h (x+(B*t) • ω.val) by field_simp]
  rw [show t^3*h x * (B^3 / (B*weight h x*t)^3) = 1 by
    rw [mul_pow,mul_pow,weight_cube hh x]; field_simp]

/-- Under the radial substitution the weighted polar integrand becomes the directed kernel
times a constant. -/
theorem dir_substitution (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ) {t B : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hu : t ≤ scale h x) (ω : S) :
    h x * (weight h x * (3 * (B*weight h x * ((B*weight h x*t)^2 *
      dirWeight e B h x ((B*weight h x*t) • ω.val))))) = 3*B^2*dirCore e B h t x ω := by
  have hw := weight_pos hh x
  have hx := hh.pos x
  rw [dirCore, flat_local hh x hB ht hu ω, mul_left_comm e (t^3*h x)]
  rw [show max (t^3*h x * (e * (min (ratio h x ((B*weight h x*t) • ω.val))
      (B^3 / ‖(B*weight h x*t) • ω.val‖^3) - 1))) 0 =
      t^3*h x * max (e * (min (ratio h x ((B*weight h x*t) • ω.val))
      (B^3 / ‖(B*weight h x*t) • ω.val‖^3) - 1)) 0 by
      rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]]
  have h1 : ‖ω.val‖ = 1 := by simp
  rw [dirWeight, norm_smul,Real.norm_of_nonneg (by positivity),h1,mul_one]
  generalize max _ (0:ℝ) = m
  field_simp
  ring_nf
  rw [weight_cube hh x,mul_comm]

/-- Integrate the substituted kernel up to the density-dependent scale to recover the directed
moment. -/
theorem dir_moment_identity (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ)
    {B : ℝ} (hB : 0 < B) :
    moment h (Pdir e B h) x = 3*B^2 * ∫ t in Ioc (0:ℝ) (scale h x),
      ∫ ω : S, dirCore e B h t x ω ∂unitSphereMeasure := by
  have hw := weight_pos hh x
  have hs : 0 < scale h x := inv_pos.mpr hw
  let f : ℝ → ℝ := fun r => r^2 * ∫ ω : S, dirWeight e B h x (r • ω.val) ∂unitSphereMeasure
  have hc := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=scale h x) f (B*weight h x)
  rw [smul_eq_mul, mul_zero, show B*weight h x*scale h x = B by unfold scale; field_simp] at hc
  rw [moment,directed_polar hh x e hB.le,← hc, ← intervalIntegral.integral_of_le hs.le]
  simp only [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine ae_of_all _ fun t ht => ?_
  rw [uIoc_of_le hs.le] at ht
  unfold f
  simp only [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => dir_substitution hh x e hB ht.1 ht.2 ω)

end YongLi
