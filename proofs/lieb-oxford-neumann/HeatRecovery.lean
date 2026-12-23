module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatForce

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {a c s r t : ℝ} {x y e : V} {w : ℝ → ℝ} {u v : V → ℝ}

variable {b B A : ℝ}

private theorem obstacle_below {ρ δ : ℝ} {p : V}
    (hp : ρ + ‖p‖ ≤ B) (hu : Continuous u)
    (hi : (∫ z in ball (0 : V) B, heatObstacle s b b e z (u z)) <
      volume.real (ball p ρ) * δ ^ 2) :
    ∃ z ∈ ball p ρ, heatObstacle s b b e z (u z) < δ^2 := by
  let F := fun z => heatObstacle s b b e z (u z)
  have hs : ball p ρ ⊆ ball (0:V) B :=
    ball_subset_ball' (by rwa [dist_zero_right])
  have hf : Continuous F := by unfold F heatObstacle; fun_prop
  have hF : IntegrableOn F (ball (0:V) B) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hn : 0 ≤ᵐ[volume.restrict (ball (0:V) B)] F :=
    Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_contra! h
  have ha := setIntegral_mono_on (integrableOn_const (C := δ^2) measure_ball_lt_top.ne)
    (hF.mono_set hs) measurableSet_ball h
  rw [setIntegral_const,smul_eq_mul] at ha
  exact hi.not_ge (ha.trans (setIntegral_mono_set hF hn (Eventually.of_forall hs)))

/-- A small integral of the soft obstacle forces both pole values.
The comparison function may differ slightly from the energy test. -/
theorem heatObstacle_recover (hb : 0 ≤ b) (hB : b < B) (he : ‖e‖ = 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u v : V → ℝ,
      LipschitzWith 1 u ∧ LipschitzWith 1 v ∧
      (∀ x, u x ∈ Icc 0 s) ∧ (∀ x, v x ∈ Icc 0 s) ∧
      (∀ x, |u x - v x| ≤ ε) ∧ dirichlet B v ≤ A + ε ∧
      (∫ z in ball (0:V) B, heatObstacle s b b e z (u z)) ≤ ε) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ A := by
  apply pole_limit
  intro ε hε
  let p := b • e
  let q := (-b) • e
  let ρ := min (ε/8) (B-b)
  have hr : 0 < ρ := lt_min (by positivity) (sub_pos.mpr hB)
  have hr' : ρ ≤ ε/8 := min_le_left _ _
  have hs : ρ ≤ B-b := min_le_right _ _
  have hp : ρ + ‖p‖ ≤ B := by
    rw [show p = b • e from rfl, norm_smul, he, mul_one, Real.norm_of_nonneg hb]
    linarith only [hs]
  have hq : ρ + ‖q‖ ≤ B := by
    rw [show q = (-b) • e from rfl,norm_smul, he,mul_one,norm_neg,Real.norm_of_nonneg hb]
    linarith only [hs]
  let M := fun y : V => volume.real (ball y ρ) * (ε/2)^2
  have hm (y : V) : 0 < M y :=
    mul_pos (ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne)
      (by positivity)
  let η := min (ε/4) (min (M p/2) (M q/2))
  have hη : 0 < η := lt_min (by positivity)
    (lt_min (half_pos (hm p)) (half_pos (hm q)))
  have h₁ : η ≤ ε/4 := min_le_left _ _
  have h₂ : η < M p := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self (hm p))
  have h₃ : η < M q := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self (hm q))
  obtain ⟨f,g,hf,hg,_,hb',hc,hd,hi⟩ := h η hη
  refine ⟨g,hg,hb',?_,?_,hd.trans (by linarith only [h₁,hε])⟩
  · obtain ⟨z,hz,ha⟩ := obstacle_below hp hf.continuous (hi.trans_lt h₂)
    unfold heatObstacle at ha
    have hleft := lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt ha)
    have hx := (le_max_right _ _).trans_lt hleft
    have hy := hg.dist_le_mul z p
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hy
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz' hy
    change ‖z-b • e‖ < ρ at hz'
    change |g (b • e)-s| ≤ ε
    rw [abs_of_nonpos (sub_nonpos.mpr (hb' _).2)]
    change |g z-g (b • e)| ≤ ‖z-b • e‖ at hy
    linarith only [hx,hz', (abs_le.mp hy).2,(abs_le.mp (hc z)).2,h₁,hr']
  · obtain ⟨z,hz,ha⟩ := obstacle_below hq hf.continuous (hi.trans_lt h₃)
    unfold heatObstacle at ha
    have hright := lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt ha)
    have hx := (le_max_right _ _).trans_lt hright
    have hy := hg.dist_le_mul z q
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hy
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz' hy
    have heq : z-q = z+b • e := by unfold q; module
    rw [heq] at hz' hy
    change |g q| ≤ ε
    rw [abs_of_nonneg (hb' q).1]
    linarith only [hx,hz', (abs_le.mp hy).1,(abs_le.mp (hc z)).1,h₁,hr']

end Neumann
