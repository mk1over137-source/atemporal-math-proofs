module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiCell

@[expose] public section

/-!
Integrating the cell estimate in normalized coordinates and undoing the density-dependent
translation and dilation.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Raising the density ratio to the four-thirds power commutes with division. -/
theorem scaled_density (hh : PositiveDensity h cap decay) (x u : R3) :
    ratio h x u ^ (4/3:ℝ) =
    h (x + scale h x • u) ^ (4/3:ℝ) / h x ^ (4/3:ℝ) :=
  Real.div_rpow (hh.pos _).le (hh.pos x).le _

/-- Lower bound the integral of the scaled density on a cell using its volume and the negative
oscillation. -/
theorem cell_integral (hh : PositiveDensity h cap decay) (x : R3) {U : Set R3}
    (hm : MeasurableSet U) (hb : U ⊆ ball (0:R3) (5/4))
    {a : ℝ} (ha : a ≤ 1/0.78) (hv : a ≤ raw.space.real U) :
    a - Real.sqrt (3 * Pdir (-1) (5/4) h x) ≤
    ∫ u in U, ratio h x u ^ (4/3:ℝ) ∂ν := by
  have hnn (u : R3) : 0 ≤ ratio h x u := div_nonneg (hh.pos _).le (hh.pos x).le
  have hi : IntegrableOn (fun u => ratio h x u ^ (4/3:ℝ)) U ν := by
    have hcon : Continuous (fun u => ratio h x u ^ (4/3:ℝ)) := by
      have := hh.smooth.continuous
      unfold ratio
      fun_prop (disch := norm_num)
    have hh' := (integrableOn_ball_of_continuous hcon 0 (5/4)).mono_set hb
    unfold IntegrableOn at *
    rw [C0.Y.raw_space_eq,Measure.restrict_smul]
    exact hh'.smul_measure ENNReal.ofReal_ne_top
  refine recover ha (integral_nonneg fun u => Real.rpow_nonneg (hnn u) _)
    (pdir_nn _ _ _ _) ?_
  intro t ht ht1
  have ht' : 0 ≤ t - t^2 := by nlinarith
  have hU : ν U ≠ ⊤ := by
    apply ne_of_lt
    rw [C0.Y.raw_space_eq, smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono hb) measure_ball_lt_top)
  have he := err_integrable hh x
  have heim := he.mono_set hb
  have low : ∀ u ∈ U, t-t^2 ≤ t * ratio h x u ^ (4/3:ℝ) + (5/9)*err h x u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst u
      simp [ratio,err,(hh.pos x).ne',sub_le_self t (sq_nonneg t)]
    have hbu := hb hu
    rw [mem_ball,dist_zero_right] at hbu
    exact scalar_cell (norm_pos_iff.mpr hu0) hbu.le (hnn u) ht
  have hm' := setIntegral_mono_on (μ:=ν) (integrableOn_const hU)
    (hi.const_mul t |>.add (heim.const_mul (5/9))) hm low
  rw [setIntegral_const,smul_eq_mul,integral_add' (hi.const_mul t) (heim.const_mul (5/9)),
      integral_const_mul,integral_const_mul] at hm'
  have hu' : (∫ u in U, err h x u ∂ν) ≤ Pdir (-1) (5/4) h x :=
    setIntegral_mono_set he (ae_of_all _ fun u => div_nonneg (sq_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun _ h => hb h)
  linarith only [hm', hu',mul_le_mul_of_nonneg_left hv ht']

/-- Recover the integral of the original density power over a physical cell. -/
theorem scale_integral (hh : PositiveDensity h cap decay) (x : R3)
    (D : Set R3) (hd : MeasurableSet D) :
    let U := (fun u => x + scale h x • u) ⁻¹' D
    weight h x * (∫ u in U, ratio h x u ^ (4/3:ℝ) ∂ν) =
      ∫ y in D, h y ^ (4/3:ℝ) ∂ν := by
  intro U
  have hs := weight_pos hh x
  have hr : 0 < scale h x := inv_pos.mpr hs
  have hU : MeasurableSet U := by exact hd.preimage (by fun_prop)
  let F := D.indicator (fun y => h y ^ (4/3:ℝ))
  have hf : U.indicator (fun u => ratio h x u ^ (4/3:ℝ)) =
      (fun u => F (x + scale h x • u) / h x ^ (4/3:ℝ)) := by
    ext u
    unfold F
    by_cases hu : u ∈ U
    · rw [indicator_of_mem hu, indicator_of_mem (show x + scale h x • u ∈ D from hu)]
      exact scaled_density hh x u
    rw [indicator_of_notMem hu,indicator_of_notMem (show x + scale h x • u ∉ D from hu),zero_div]
  rw [← integral_indicator hU, hf, ← integral_indicator hd, C0.Y.raw_space_eq,
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,integral_div,
    Measure.integral_comp_smul_of_nonneg volume (fun y => F (x+y)) (scale h x)
      (hR:=hr.le),finrank_euclideanSpace_fin, integral_add_left_eq_self,smul_eq_mul]
  have hc : weight h x ^ 3 = h x := by
    rw [weight, ← Real.rpow_mul_natCast (hh.pos x).le]; norm_num
  have hw : h x ^ (4/3:ℝ) = h x * weight h x := by
    rw [weight,show (4/3:ℝ) = 1 + 1/3 by norm_num,Real.rpow_add (hh.pos x),Real.rpow_one]
  rw [scale,inv_pow, inv_inv,hc,hw]
  unfold F
  have hx := hh.pos x
  field_simp

end YongLi
