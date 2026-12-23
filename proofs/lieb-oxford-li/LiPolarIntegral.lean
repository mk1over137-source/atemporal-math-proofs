module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §5. Proofs assisted by OpenAI Codex.
public import LiPolarProfile

@[expose] public section

/-!
# Polar integration of the site loss

The sphere measure has total mass one and the radial volume element is `3*t^2 dt`.
Rescaling the losing density at a site produces the integral needed for the overlap bound.
-/

open MeasureTheory Set Metric Filter
open scoped Topology Gradient ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
open LiebOxford.BlueprintVerify.ObstacleLift
open Neumann.YongLi.Overlap
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space
local notation "S₂" => Metric.sphere (0:R3) 1
local notation "Q" => Neumann.YongLi.Overlap.tangent
variable {N : ℕ} {h : R3 → ℝ} {cap decay s t : ℝ} {ω : R3}

local notation "Ω" => unitSphereMeasure
local notation "dr" => volume.restrict (Ioi (0:ℝ))
local notation "π₂" => unitSphereMeasure.prod (volume.restrict (Ioi (0:ℝ)))

/-- Restrict a function to a ray and include the normalized radial Jacobian `3*t^2`. -/
def polarLine (f : R3 → ℝ) (n : S₂) (t : ℝ) := 3*t^2*f (t • n.val)

/-- Spherical Fubini with sphere measure normalized to total mass one. -/
theorem polar_average {f : R3 → ℝ} (hf : Measurable f) (hi : Integrable f ν)
    (hn : ∀ x, 0 ≤ f x) :
    (∀ᵐ n ∂Ω, Integrable (polarLine f n) dr) ∧
    Integrable (fun n => ∫ t in Ioi (0:ℝ), polarLine f n t) Ω ∧
    (∫ n, ∫ t in Ioi (0:ℝ), polarLine f n t ∂volume ∂Ω) = ∫ x, f x ∂ν := by
  let g := Function.uncurry (polarLine f)
  have hg : Measurable g := by unfold g Function.uncurry polarLine; fun_prop
  have hgn (x : S₂ × ℝ) : 0 ≤ g x :=
    mul_nonneg (by positivity) (hn _)
  have he : (∫⁻ p, ENNReal.ofReal (g p) ∂π₂) = ENNReal.ofReal (∫ x, f x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
      Z.raw_polar_lintegral hf.ennreal_ofReal (0:R3),
      lintegral_prod_symm _ hg.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro t
    simp only [g,Function.uncurry_apply_pair,polarLine,zero_add,
      ENNReal.ofReal_mul (show 0 ≤ (3:ℝ)*t^2 by positivity)]
    rw [lintegral_const_mul _ (by fun_prop)]
  have hgi : Integrable g π₂ := by
    refine ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp_rw [Real.norm_of_nonneg (hgn _)]
    rw [he]
    exact ENNReal.ofReal_lt_top
  refine ⟨(integrable_prod_iff hg.aestronglyMeasurable).mp hgi |>.1,
    hgi.integral_prod_left, ?_⟩
  change (∫ n, ∫ t, g (n,t) ∂dr ∂Ω) = _
  rw [← integral_prod g hgi,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgn) hg.aestronglyMeasurable,he,
    ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- Losing density outside the winner cell, translated to the site and rescaled so that its
integral equals the local scale times the overlap loss. -/
def polarDensity (h : R3 → ℝ) (X : Config N) (i : Fin N) (u : R3) :=
  (scale h (X i))^4 * ((winnerCell h X i)ᶜ).indicator (losingDensity h X i)
    (X i + scale h (X i) • u)

/-- The rescaled loss density is nonnegative at every point. -/
theorem polar_density_nn (ht : TrialDensity h cap decay) (X : Config N) (i : Fin N) (u : R3) :
    0 ≤ polarDensity h X i u :=
  mul_nonneg (by positivity) (indicator_nonneg (fun y _ => losingDensity_nonneg ht X i y) _)

/-- The rescaled density is measurable and integrable, with integral equal to the scaled site
loss. -/
theorem polar_density (ht : TrialDensity h cap decay) {X : Config N}
    (hx : Function.Injective X) (i : Fin N) :
    Measurable (polarDensity h X i) ∧ Integrable (polarDensity h X i) ν ∧
    (∫ u, polarDensity h X i u ∂ν) = scale h (X i) * L h X i := by
  obtain ⟨hw,_,_,_,hi,_⟩ := T2.B.l5Config_of T2.A.trial ht (Fin.pos i) X hx
  have hm := (hw i).1.compl
  have hg := (integrable_indicator_iff hm).mpr (hi i).2.1
  obtain ⟨_,_,_,hr,hg',_⟩ := T2.A.trial ht
  have hl : Measurable (losingDensity h X i) := by
    exact ((T2.B.pool_regularity ht).1.mul
      (hr.comp (measurable_const.prodMk measurable_id))).add
      (measurable_const.mul
        ((hg'.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2))
  let s := scale h (X i)
  let G := ((winnerCell h X i)ᶜ).indicator (losingDensity h X i)
  have hs : 0 < s := (polar_scale ht.positive _).1
  refine ⟨measurable_const.mul ((hl.indicator hm).comp (by fun_prop)),
    Z.integrable_raw_iff.mpr (((Z.integrable_raw_iff.mp hg).comp_add_left (X i)).comp_smul
      hs.ne' |>.const_mul _),?_⟩
  rw [L,← integral_indicator hm,Z.raw_integral,Z.raw_integral]
  change c^3 • (∫ u : R3, s^4*G (X i+s • u)) = s*(c^3 • (∫ y, G y))
  rw [smul_eq_mul,smul_eq_mul,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun v => G (X i+v)) s (hR:=hs.le),
    finrank_euclideanSpace_fin,integral_add_left_eq_self,smul_eq_mul]
  field_simp

end YongLi
