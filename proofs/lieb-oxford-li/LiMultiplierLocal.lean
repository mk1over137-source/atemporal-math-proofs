module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierShortfall

@[expose] public section

/-! The excess-mass trial on each translated ball, including the
factor θ³ and the untruncated charge. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- The local scale cubed is the reciprocal of the density. -/
theorem scale_cube (hh : PositiveDensity h cap decay) (x : R3) :
    scale h x ^ 3 = (h x)⁻¹ := by rw [scale,inv_pow,weight_cube hh x]

/-- Rewrite the scaled density on a translated trial ball in coordinates centered at the
reference site. -/
theorem rescale_shift (hh : PositiveDensity h cap decay) (x y z : R3) (a θ : ℝ) :
    (θ*scale h x)^3 * h (x + scale h x • y + (a*(θ*scale h x)) • z) =
      θ^3*ratio h x (y+(a*θ) • z) := by
  rw [ratio,smul_add,smul_smul,show scale h x * (a*θ) = a*(θ*scale h x) by ring,
    ← add_assoc,mul_pow,scale_cube hh x,div_eq_mul_inv]
  ring

/-- The mass removed by clipping dominates the scaled source on the allowed range of scales. -/
theorem excess_local_le (h : R3 → ℝ) (x u : R3) {θ : ℝ}
    (ht : θ ∈ Icc (2/B) 1) :
    θ^3 * source h x u ≤ θ^3*ratio h x u - min (θ^3*ratio h x u) 1 := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have h1 : 1 ≤ θ^3*(B/2)^3 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith only [(div_le_iff₀ (by norm_num [B] : 0 < B)).mp ht.1])
  refine le_trans (mul_le_mul_of_nonneg_left (source_le h x u) (show 0 ≤ θ^3 by positivity)) ?_
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]
  refine max_le ?_ (sub_nonneg.mpr (min_le_left _ _))
  linarith only [min_le_right (θ^3*ratio h x u) 1,h1]

/-- The tail kernel at a translated center controls the trial value weighted by the captured
source mass. -/
theorem local_quadratic (hh : PositiveDensity h cap decay) (x : R3) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7))
    {y : R3} (hy : y ∈ ball (0:R3) ((B-a)*θ)) :
    siteMass h x θ a y / a^3 * trial θ a (optL (positiveAmp h x) θ a) (positiveAmp h x) ≤
      Ktail h a (θ*scale h x) (x+scale h x • y) := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  let f := fun u => θ^3*ratio h x u
  let g := fun u => min (f u) 1
  let F := fun z => f (y+(a*θ) • z)
  let G := fun z => g (y+(a*θ) • z)
  have hf : Continuous f := continuous_const.mul (ratio_smooth hh x).continuous
  have hg : Continuous g := hf.min continuous_const
  have hF : Integrable F disk := disk_integrable (by unfold F; fun_prop)
  have hG : Integrable G disk := disk_integrable (by unfold G; fun_prop)
  have hγ : 0 ≤ 1 - ∫ z, G z ∂disk := by
    have hle := integral_mono hG (integrable_const (1:ℝ)) (fun _ => min_le_right _ _)
    rw [integral_const,probReal_univ,one_smul] at hle
    exact sub_nonneg.mpr hle
  have hdiff : 1-θ^3-θ^2*Real.sqrt (B/a^3)*positiveAmp h x ≤ 1 - ∫ z, G z ∂disk := by
    have hc := short_cont hh x θ
    have hi := integral_mono (hG.sub (integrable_const (θ^3)))
      (disk_integrable (f:=fun z => short h x θ (y+(a*θ) • z)) (by fun_prop))
      (fun _ => le_max_left _ _)
    rw [integral_sub' hG (integrable_const _),integral_const,probReal_univ,one_smul] at hi
    linarith only [hi,short_mean hh x ht ha hy]
  have hpw : siteMass h x θ a y / a^3 ≤ (∫ z, F z ∂disk) - ∫ z, G z ∂disk := by
    have h1 := setIntegral_mono_on ((source_integrable hh x).integrableOn.const_mul (θ^3))
      (local_integrable (hf.sub hg) y (a*θ)) measurableSet_ball
      (fun u _ => excess_local_le h x u ht)
    rw [integral_const_mul,disk_scale (f-g) y (show 0 < a*θ by positivity)] at h1
    change θ^3 * siteMass h x θ a y ≤ (a*θ)^3 * ∫ z, F z - G z ∂disk at h1
    rw [integral_sub hF hG] at h1
    rw [div_le_iff₀ (pow_pos ha' 3)]
    apply le_of_mul_le_mul_left _ (pow_pos ht' 3)
    linarith only [h1]
  let p := siteMass h x θ a y / a^3
  have hp : 0 ≤ p := div_nonneg (siteMass_range hh x θ a y).1 (by positivity)
  have hu : p ≤ (3/4)/a^3 := div_le_div_of_nonneg_right (siteMass_range hh x θ a y).2 (by positivity)
  obtain ⟨hl,hl'⟩ := optL_range (positiveAmp h x) θ a
  have htrial := LiMass.tail_quadratic hγ hp hpw hu hl'
  rw [show 1 - (∫ z, G z ∂disk) - ((∫ z, F z ∂disk) - (∫ z, G z ∂disk)) =
      1 - ∫ z, F z ∂disk by ring] at htrial
  unfold Ktail flat
  simp_rw [rescale_shift hh x y]
  refine le_trans ?_ htrial
  apply mul_le_mul_of_nonneg_left _ hp
  refine le_trans ?_ (le_max_left _ _)
  unfold trial
  rw [← mul_div_assoc (_^2) (3/4) (a^3)]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hdiff (mul_nonneg (by norm_num) hl)) _

end YongLi
