module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierLocal
public import LiJensenMeas

@[expose] public section

/-! Excess mass at one site against the physical tail kernel. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- The tail cost of a positive density at a positive scale is at most one. -/
theorem Ktail_one (hh : PositiveDensity h cap decay) (a : ℝ) {t : ℝ}
    (ht : 0 < t) (y : R3) : Ktail h a t y ≤ 1 := by
  have hc := hh.smooth.continuous
  have hi : Integrable (fun z => flat h t (y + (a*t) • z)) disk :=
    disk_integrable (by unfold flat; fun_prop)
  have hl : 0 ≤ ∫ z, flat h t (y + (a*t) • z) ∂disk :=
    integral_nonneg fun _ => le_min (mul_nonneg (pow_pos ht 3).le (hh.pos _).le) zero_le_one
  have h1 := integral_mono hi (integrable_const (1:ℝ)) (fun _ => min_le_right _ _)
  rw [integral_const,probReal_univ,one_smul] at h1
  unfold Ktail
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_one₀ (sub_nonneg.mpr h1)
    (sub_le_self _ hl))

/-- The integral over translated centers controls the product of the cap fraction, excess and
trial value in scaled coordinates. -/
theorem local_scaled (hh : PositiveDensity h cap decay) (x : R3) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7)) :
    θ^3 * LiMass.Grid.cap θ a * excess h x *
      trial θ a (optL (positiveAmp h x) θ a) (positiveAmp h x) ≤
      ∫ y in ball (0:R3) ((B-a)*θ), Ktail h a (θ*scale h x) (x+scale h x • y) ∂ν := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hs : 0 < scale h x := inv_pos.mpr (weight_pos hh x)
  have ht0 := mul_pos ht' hs
  have hm := Ktail_measurable hh (a:=fun _ : R3 => a) (t:=fun _ => θ*scale h x)
    (x:=fun y => x+scale h x • y) measurable_const measurable_const (by fun_prop)
  let U := ball (0:R3) ((B-a)*θ)
  have hi : IntegrableOn (fun y => Ktail h a (θ*scale h x) (x+scale h x • y)) U ν := by
    refine (integrableOn_const (C:=(1:ℝ)) (μ:=ν) (raw_ball_finite _ _)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Ktail_nonneg hh a (θ*scale h x) _)]
    exact Ktail_one hh _ ht0 _
  obtain ⟨hmass,hlo⟩ := siteMass_integral hh x ht ha
  let c := trial θ a (optL (positiveAmp h x) θ a) (positiveAmp h x)
  have hineq := setIntegral_mono_on ((hmass.div_const (a^3)).mul_const c) hi
    measurableSet_ball (fun _ hy => local_quadratic hh x ht ha hy)
  rw [integral_mul_const,integral_div] at hineq
  refine le_trans ?_ hineq
  apply mul_le_mul_of_nonneg_right _ (optL_nonneg _ _ ha')
  rw [le_div_iff₀ (pow_pos ha' 3)]
  linarith only [hlo]

/-- Undo the site dilation in an integral over a ball, introducing the local density as a
volume multiplier. -/
theorem excess_scale (hh : PositiveDensity h cap decay) (x : R3) {r : ℝ} (hr : 0 < r)
    (f : R3 → ℝ) :
    (∫ y in ball (0:R3) r, f (x + scale h x • y) ∂ν) =
      h x * ∫ y in ball x (r*scale h x), f y ∂ν := by
  have hs : 0 < scale h x := inv_pos.mpr (weight_pos hh x)
  have hx := hh.pos x
  rw [disk_scale _ 0 hr,disk_scale f x (mul_pos hr hs),mul_pow,scale_cube hh x]
  simp only [zero_add,smul_smul,mul_comm (scale h x) r]
  field_simp

/-- Bound the optimized excess contribution at a site by the tail cost on its physical ball. -/
theorem excess_point (hh : PositiveDensity h cap decay) (x : R3) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7)) :
    excess h x * H (positiveAmp h x) θ a ≤ (1-a^4)/(2*θ^8*(B-a)^3)*h x*
      (∫ y in ball x ((B-a)*(θ*scale h x)), Ktail h a (θ*scale h x) y ∂ν) := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb : 0 < B-a := by unfold B; linarith [ha.2]
  have h1 : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha'.le (by linarith [ha.2]))
  have he := local_scaled hh x ht ha
  rw [excess_scale hh x (mul_pos hb ht') (Ktail h a (θ*scale h x)),
    mul_assoc (B-a) θ] at he
  rw [mul_assoc _ (h x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_of_eq
  rw [H,factor]
  field_simp

end YongLi
