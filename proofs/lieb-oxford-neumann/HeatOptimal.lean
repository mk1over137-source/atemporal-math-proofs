module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatTangent

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

/-- Integral of the penalized cost density over ordered pairs of points. -/
def heatJ (B m h a r t s : ℝ) (e : V) (u : V → ℝ) :=
  ∫ z, heatIntegrand B m h a r t s e u z ∂μ₂

theorem heatRow_zero (hh : 0 < h) (hu : HeatTrial r t s e u)
    (hi : Integrable (heatRow B m h u v) μ₂) :
    (∫ z, heatRow B m h u v z ∂μ₂) = 0 := by
  rw [integral_prod _ hi]
  suffices hf : ∀ x, (∫ y, heatRow B m h u v (x,y)) = 0 by
    simp_rw [hf]
    exact integral_zero _ _
  intro x
  let k := fun y => heatDensity h ‖heatDrift B (m*h) x - y‖
  have hk : (∫ y, k y) = 1 :=
    (integral_sub_left_eq_self (fun z : V => heatDensity h ‖z‖) volume _).trans
      (heatDensity_mass hh)
  have hki : Integrable k := by
    by_contra han
    exact one_ne_zero (hk.symm.trans (integral_undef han))
  have hiu : Integrable (fun y => k y*u y) := by
    refine (hki.mul_const s).mono'
      (hki.1.mul hu.lip.continuous.aestronglyMeasurable) ?_
    filter_upwards with y
    have hp : 0 ≤ k y := heatDensity_nonneg hh _
    rw [Real.norm_of_nonneg (mul_nonneg hp (hu.bounds y).1)]
    exact mul_le_mul_of_nonneg_left (hu.bounds y).2 hp
  let q := heatEval B m h u x
  have hf (y : V) : heatRow B m h u v (x,y) =
      (heatWeight B m ‖x‖ * (k y*q - k y*u y)) * (v x-u x) := by
    simp only [heatRow,heatPair,k,q]
    ring
  simp_rw [hf]
  rw [integral_mul_const,integral_const_mul,integral_sub (hki.mul_const _) hiu,
    integral_mul_const,hk,one_mul,show (∫ y, k y*u y) = q from rfl,sub_self,mul_zero,zero_mul]

theorem heat_optimality (ha : 0 ≤ a) (he : ‖e‖ = 1) (hst : s ≤ r + t)
    (hu : heatStep B (m * h) h a r t s e u = u) (hh : 0 < h)
    (hu' : HeatTrial r t s e u) (hv : ∀ x, v x ∈ Icc 0 s)
    (h₁ : Integrable (heatIntegrand B m h a r t s e u) μ₂)
    (h₂ : Integrable (heatIntegrand B m h a r t s e v) μ₂)
    (h₃ : Integrable (heatRow B m h u v) μ₂) (h₄ : Integrable (heatDefect B m h) μ₂) :
    heatJ B m h a r t s e u ≤ heatJ B m h a r t s e v +
      2*s*(∫ z, heatDefect B m h z ∂μ₂) := by
  let D := heatGap B m h a r t s e u v
  have hi : Integrable D μ₂ := (h₁.sub h₂).add (h₃.const_mul 4)
  have htot := integral_mono (hi.add hi.swap) (h₄.const_mul (4*s))
    (heat_gap_pair ha he hst hu hh hu' hv)
  simp only [Pi.add_apply,Function.comp_apply] at htot
  rw [integral_add hi (show Integrable (fun z => D z.swap) μ₂ from hi.swap),
    integral_prod_swap,integral_const_mul] at htot
  have hm : (∫ z, D z ∂μ₂) = heatJ B m h a r t s e u - heatJ B m h a r t s e v := by
    have hd : Integrable (fun z => heatIntegrand B m h a r t s e u z -
        heatIntegrand B m h a r t s e v z) μ₂ := h₁.sub h₂
    simp only [D,heatGap]
    rw [integral_add hd (h₃.const_mul _),integral_sub h₁ h₂,integral_const_mul,
      heatRow_zero hh hu' h₃,mul_zero,add_zero]
    rfl
  linarith only [htot,hm]

end Neumann
