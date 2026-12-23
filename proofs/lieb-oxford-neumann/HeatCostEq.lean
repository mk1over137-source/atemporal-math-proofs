module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatCost

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

variable {l : ℝ}

theorem heatJ_eq (hB : 0 < B) (hm : 0 < m) (hh : 0 < h) (hl : 0 ≤ l)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc 0 s) (r t : ℝ) (e : V) :
    heatJ B m h (h*l) r t s e u = 2*h * heatCost B m h l s r t e u := by
  have hi := heatIntegrand_int hB hm hh (mul_nonneg hh.le hl) hc hu r t e
  have hp := (heatObstacle_split r t e (fun z => heatWeight_nonneg B m ‖z‖)
    (heatWeight_moments hB hm).1 hc hu).1
  let F (x : V) := ∫ y : V, heatIntegrand B m h (h*l) r t s e u (x,y)
  let W := fun x : V => heatWeight B m ‖x‖ * heatObstacle s r t e x (u x)
  have hF : Integrable F := hi.integral_prod_left
  have h1 (x : V) : heatWeight B m ‖x‖ *
      ((∫ y : V, heatDensity h ‖heatDrift B (m*h) x-y‖ * (u x-u y)^2)/(2*h)) =
      F x / (2*h) - l * W x := by
    let k := fun y => heatDensity h ‖heatDrift B (m*h) x-y‖
    have hk : (∫ y, k y) = 1 :=
      (integral_sub_left_eq_self (fun z : V => heatDensity h ‖z‖) volume _).trans
        (heatDensity_mass hh)
    have hki : Integrable k := by
      by_contra han
      exact one_ne_zero (hk.symm.trans (integral_undef han))
    have hku : Integrable (fun y => k y*(u x-u y)^2) := by
      refine (hki.mul_const (s^2)).mono'
        (hki.1.mul ((continuous_const.sub hc).pow 2).aestronglyMeasurable) ?_
      filter_upwards with y
      have ht : |u x-u y| ≤ s := by
        rw [abs_le]
        constructor <;> linarith [(hu x).1,(hu x).2,(hu y).1,(hu y).2]
      have hky : 0 ≤ k y := heatDensity_nonneg hh _
      rw [Real.norm_of_nonneg (mul_nonneg hky (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2) hky
    let A := 2*(h*l)*heatObstacle s r t e x (u x)
    have heq (y : V) : heatIntegrand B m h (h*l) r t s e u (x,y) =
        heatWeight B m ‖x‖ * (k y * (u x-u y)^2 + k y * A) := by
      simp only [heatIntegrand,heatPair,A,k]
      ring
    simp only [F,heq]
    rw [integral_const_mul,integral_add hku (hki.mul_const A),integral_mul_const,hk]
    unfold W A k
    field_simp
    ring
  unfold heatJ heatCost heatDir heatPenalty
  rw [integral_prod _ hi]
  simp_rw [h1]
  rw [integral_sub (hF.div_const _) (hp.const_mul _),integral_div,integral_const_mul]
  change (∫ x, F x) = 2*h*((∫ x, F x)/(2*h) - l * (∫ x, W x) + l * (∫ x, W x))
  rw [sub_add_cancel,mul_div_cancel₀ _ (by positivity)]

end Neumann
