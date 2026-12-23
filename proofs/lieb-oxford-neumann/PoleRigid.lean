module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FinitePinned

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

/-- Contractions of the range decrease the energy, by comparison
at each dyadic level and passage to the limit. -/
theorem range_contraction (B : ℝ) (hf : LipschitzWith 1 f)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    dirichlet B (φ ∘ f) ≤ dirichlet B f := by
  have hg : LipschitzWith 1 (φ ∘ f) := by simpa using hφ.comp hf
  apply le_of_tendsto_of_tendsto' (meshEnergy_tendsto hg.lipschitzOnWith)
    (meshEnergy_tendsto hf.lipschitzOnWith)
  intro n
  unfold meshEnergy
  refine mul_le_mul_of_nonneg_left (integral_mono (pointCost_integrable hg.lipschitzOnWith n)
    (pointCost_integrable hf.lipschitzOnWith n) ?_) (by positivity)
  intro x
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [sq_le_sq]
  simpa only [Function.comp_apply, Real.dist_eq, NNReal.coe_one, one_mul] using
    hφ.dist_le_mul (f (x + step n • EuclideanSpace.basisFun (Fin 3) ℝ i)) (f x)

theorem shift_energy (B : ℝ) (f : V → ℝ) (c : ℝ) :
    dirichlet B (fun x => f x - c) = dirichlet B f := by
  unfold dirichlet
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp
  rw [fderiv_sub_const]

private theorem half_lip (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (fun x => (f x + g x)/2) ∧ LipschitzWith 1 (fun x => (f x - g x)/2) := by
  constructor <;> apply LipschitzWith.of_dist_le_mul <;> intro x y <;>
    have h₁ := hf.dist_le_mul x y <;> have h₂ := hg.dist_le_mul x y <;>
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at h₁ h₂ ⊢ <;>
    constructor <;> linarith

/-- Exact convexity remainder, with no differentiability assumptions
at the evaluation points. -/
theorem pole_parallelogram (B : ℝ) (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    dirichlet B (fun x => (f x + g x)/2) + dirichlet B (fun x => (f x - g x)/2) =
      (dirichlet B f + dirichlet B g)/2 := by
  obtain ⟨hp,hm⟩ := half_lip hf hg
  have hlim {k : V → ℝ} (hk : LipschitzWith 1 k) := meshEnergy_tendsto (B := B) hk.lipschitzOnWith
  refine tendsto_nhds_unique_of_eventuallyEq ((hlim hp).add (hlim hm))
    (((hlim hf).add (hlim hg)).div_const 2) (Eventually.of_forall fun n => ?_)
  dsimp only
  unfold meshEnergy
  rw [← mul_add, ← mul_add, mul_div_assoc]
  have hi {k : V → ℝ} (hk : LipschitzWith 1 k) :=
    pointCost_integrable (B := B) hk.lipschitzOnWith n
  rw [← integral_add (hi hp) (hi hm), ← integral_add (hi hf) (hi hg), ← integral_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  simp only [pointCost, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem energy_separates {a : ℝ} (ha : 0 < a) (haB : a < B)
    (hf : LipschitzWith 1 f) (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ a) (h : f w < f v) :
    0 < dirichlet B f := by
  refine exact_energy_pos ha haB (sub_pos.mpr h) ?_
  refine ⟨fun x => f x - f 0,v,w,?_,sub_self _,hv,hw,sub_sub_sub_cancel_right ..,
    (shift_energy B f (f 0)).symm⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_sub_right] using hf.dist_le_mul x y

theorem pole_rigidity (hB : 0 < B) (hf : LipschitzWith 1 f) (hw : ‖w‖ < B)
    (h : dirichlet B f ≤ 0) : EqOn f (fun _ => f w) (closedBall 0 B) := by
  rw [← closure_ball (0:V) hB.ne']
  refine EqOn.closure ?_ hf.continuous continuous_const
  intro x hx
  have hm : max ‖x‖ ‖w‖ < B := max_lt (mem_ball_zero_iff.mp hx) hw
  let a := (max ‖x‖ ‖w‖ + B)/2
  have ha : 0 < a := by unfold a; linarith [norm_nonneg x,le_max_left ‖x‖ ‖w‖]
  have haB : a < B := by unfold a; linarith
  have hx' : ‖x‖ ≤ a := by unfold a; linarith [le_max_left ‖x‖ ‖w‖]
  have hw' : ‖w‖ ≤ a := by unfold a; linarith [le_max_right ‖x‖ ‖w‖]
  rcases lt_trichotomy (f x) (f w) with hlt | he | hgt
  · exact False.elim ((energy_separates ha haB hf hw' hx' hlt).not_ge h)
  · exact he
  · exact False.elim ((energy_separates ha haB hf hx' hw' hgt).not_ge h)

/-- For two fixed point values a minimizer is unique on the closed ball.
The minimality comparison here is only over that same fixed pair. -/
theorem fixed_poles_unique (hB : 0 < B) (hw : ‖w‖ < B)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hv' : f v = g v) (hw' : f w = g w)
    (hmin : ∀ u : V → ℝ, LipschitzWith 1 u → u v = f v → u w = f w →
       dirichlet B f ≤ dirichlet B u)
    (he : dirichlet B g ≤ dirichlet B f) : EqOn f g (closedBall 0 B) := by
  obtain ⟨hp,hm⟩ := half_lip hf hg
  have h := hmin _ hp (by linarith) (by linarith)
  have hd := pole_rigidity hB hm hw (by linarith only [h,he,pole_parallelogram B hf hg])
  intro x hx
  have hx' := hd hx
  dsimp at hx'
  linarith

end Neumann
