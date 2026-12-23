module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FourthGap

@[expose] public section

/-!
# Finite quadrature on a ball

A compact cover gives centers in the closed ball. Assign each point of the
open ball to the first admissible center in a fixed well-order. Each weight
is the normalized volume of one such cell. Both the centers and weights
are independent of the integrand.
-/

open Metric Set MeasureTheory
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem ball_net (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ pts : Finset V, (pts : Set V) ⊆ closedBall 0 R ∧
      ∀ x ∈ closedBall (0:V) R, ∃ y ∈ pts, dist x y ≤ δ := by
  obtain ⟨s,hs,hfin,hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:V) R) hδ
  refine ⟨hfin.toFinset, by simpa using hs, ?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
  exact ⟨y,hfin.mem_toFinset.mpr hy,(mem_ball.mp hd).le⟩

open scoped Classical in
private def ballCell (S : Finset V) (δ : ℝ) (y : V) : Set V :=
  closedBall y δ \ ⋃ z ∈ S.filter (fun z => WellOrderingRel z y), closedBall z δ

private theorem measurable_ballCell (S : Finset V) (δ : ℝ) (y : V) :
    MeasurableSet (ballCell S δ y) :=
  measurableSet_closedBall.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall)

private theorem cell_sum (S : Finset V) {δ : ℝ} {x : V} (hx : ∃ y ∈ S, dist x y ≤ δ)
    (g : V → ℝ) :
    ∃ y ∈ S, dist x y ≤ δ ∧
      (∑ z ∈ S, (ballCell S δ z).indicator (fun _ => g z) x) = g y := by
  classical
  obtain ⟨y,⟨hy,hd⟩,hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min
    {y : V | y ∈ S ∧ dist x y ≤ δ} hx
  have hcell : x ∈ ballCell S δ y := by
    refine ⟨mem_closedBall.mpr hd, ?_⟩
    intro h
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp h
    obtain ⟨hz,hzy⟩ := Finset.mem_filter.mp hz
    exact hmin z ⟨hz,mem_closedBall.mp hxz⟩ hzy
  refine ⟨y,hy,hd,?_⟩
  rw [Finset.sum_eq_single_of_mem y hy, indicator_of_mem hcell]
  intro z hz hne
  apply indicator_of_notMem
  intro h
  rcases trichotomous_of WellOrderingRel z y with hzy | hzy | hzy
  · exact hmin z ⟨hz,mem_closedBall.mp h.1⟩ hzy
  · exact hne hzy
  · exact h.2 (mem_iUnion₂.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hzy⟩,mem_closedBall.mpr hd⟩)

theorem ballRule_exists (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : Nonempty (BallRule R δ) := by
  obtain ⟨S,hS,hcover⟩ := ball_net R hδ
  let μ := volume.restrict (ball (0:V) R)
  let C := 3 / (4 * Real.pi)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨⟨S,fun y => C * μ.real (ballCell S δ y),hS,hcover,
    fun _ => mul_nonneg hC.le measureReal_nonneg,?_⟩⟩
  intro g K hK hg
  have hlip : LipschitzOnWith ⟨K,hK⟩ g (closedBall 0 R) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq]
      exact hg x hx y hy
  have hi : Integrable g μ :=
    (hlip.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0:V) R)).mono_set ball_subset_closedBall
  let F := fun (y : V) => (ballCell S δ y).indicator (fun _ => g y)
  have hF (y : V) (_hy : y ∈ S) : Integrable (F y) μ :=
    (integrableOn_const (C := g y) measure_ball_lt_top.ne).indicator (measurable_ballCell S δ y)
  have hsum : (∑ y ∈ S, C * μ.real (ballCell S δ y) * g y) =
      C * ∫ x, ∑ y ∈ S, F y x ∂μ := by
    rw [integral_finsetSum _ hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold F
    rw [integral_indicator_const _ (measurable_ballCell S δ y), smul_eq_mul, mul_assoc]
  have he : ‖∫ x in ball (0:V) R, (∑ y ∈ S, F y x) - g x‖ ≤
      K * δ * volume.real (ball (0:V) R) := by
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top ?_
    intro x hx
    obtain ⟨y,hy,hd,heq⟩ := cell_sum S (hcover x (ball_subset_closedBall hx)) g
    change ‖(∑ z ∈ S, (ballCell S δ z).indicator (fun _ => g z) x) - g x‖ ≤ _
    rw [heq,Real.norm_eq_abs,abs_sub_comm]
    exact (hg x (ball_subset_closedBall hx) y (hS hy)).trans (mul_le_mul_of_nonneg_left hd hK)
  rw [integral_sub (integrable_finsetSum S hF) hi, Real.norm_eq_abs] at he
  rw [hsum, ← mul_sub, abs_mul, abs_of_pos hC]
  refine (mul_le_mul_of_nonneg_left he hC.le).trans_eq ?_
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
  unfold C
  field_simp

end Neumann
