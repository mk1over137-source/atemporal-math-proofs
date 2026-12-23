module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiTranslate
public import LiBallTransform

@[expose] public section

/-!
# Averaging the translation identity

The spherical law gives the sinc multiplier. A pair of independent ball samples gives the
square of the ball multiplier.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open Real
variable {α : Type*} [MeasurableSpace α] {g : R3 → ℝ}

/-- The cosine of a measurable phase is integrable for a finite measure. -/
theorem cos_int (μ : Measure α) [IsFiniteMeasure μ] {p : α → ℝ} (hp : Measurable p) :
    Integrable (fun a => cos (p a)) μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun a => by simpa using abs_cos_le_one (p a))

/-- Average the translation energy using the cosine transform of a probability law. -/
theorem jump_average (h1 : Integrable g) (h2 : MemLp g 2)
    (μ : Measure α) [IsProbabilityMeasure μ] {v : α → R3} (hv : Measurable v)
    {b : R3 → ℝ} (hb : ∀ ξ, (∫ a, cos (2*π*⟪v a,ξ⟫) ∂μ) = b ξ) :
    Integrable (fun a => jump g (v a)) μ ∧
    (∫ a, jump g (v a) ∂μ) = ∫ ξ, 2*(1-b ξ)*spectrum g ξ ∂ν := by
  have hs := spec_integrable h1 h2
  have hm : Continuous (spectrum g) := (spec_continuous h1.ofReal).norm.pow 2
  let f (a : α) (ξ : R3) := 2*(1-cos (2*π*⟪v a,ξ⟫))*spectrum g ξ
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine ((hs.comp_snd μ).const_mul 4).mono' ?_ (ae_of_all _ fun ⟨a,ξ⟩ => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold f Function.uncurry
      fun_prop
    · change ‖2*(1-cos (2*π*⟪v a,ξ⟫))*spectrum g ξ‖ ≤ 4*spectrum g ξ
      have hc := cos_le_one (2*π*⟪v a,ξ⟫)
      have hn : 0 ≤ spectrum g ξ := sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hn)]
      exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos (2*π*⟪v a,ξ⟫)]) hn
  simp_rw [jump_fourier h1 h2]
  refine ⟨hf.integral_prod_left, (integral_integral_swap hf).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with ξ
  unfold f
  rw [integral_mul_const, integral_const_mul, integral_sub (integrable_const _)
    (cos_int μ (p:=fun a => 2*π*⟪v a,ξ⟫) (by fun_prop)), hb ξ]
  simp

/-- Mean jump for the difference of two independent unit-ball samples scaled by `r`. -/
def ballJump (g : R3 → ℝ) (r : ℝ) :=
  ∫ p : R3 × R3, jump g (r • (p.1-p.2)) ∂disk.prod disk

/-- The multiplier for the spherical average is twice the difference between one and sinc. -/
theorem sphere_jump (h1 : Integrable g) (h2 : MemLp g 2) (r : ℝ) :
    Integrable (fun ω : Sphere3 => jump g (r • ω.val)) unitSphereMeasure ∧
    (∫ ω : Sphere3, jump g (r • ω.val) ∂unitSphereMeasure) =
      ∫ ξ, 2*(1-sinc (r*(2*π*‖ξ‖)))*spectrum g ξ ∂ν := by
  apply jump_average h1 h2 _ (by fun_prop)
  intro ξ
  have he := sphere_cos ξ (2*π*r) 0
  simp only [add_zero,cos_zero,mul_one] at he
  simp_rw [real_inner_smul_left, real_inner_comm ξ _, ← mul_assoc]
  rw [he]
  ring_nf

/-- The average jump between two ball samples uses the squared ball transform. -/
theorem ball_jump (h1 : Integrable g) (h2 : MemLp g 2) (r : ℝ) :
    Integrable (fun p : R3 × R3 => jump g (r • (p.1-p.2))) (disk.prod disk) ∧
    ballJump g r = ∫ ξ, 2*(1-W (r*(2*π*‖ξ‖))^2)*spectrum g ξ ∂ν := by
  apply jump_average h1 h2 _ (by fun_prop)
  intro ξ
  rw [integral_prod]
  case hf => exact cos_int (disk.prod disk) (p:=fun a => 2*π*⟪r • (a.1 - a.2),ξ⟫) (by fun_prop)
  have e (u v : R3) :
      2*π*⟪r • (u-v),ξ⟫ = -(2*π*r)*⟪ξ,v⟫ + 2*π*r*⟪ξ,u⟫ := by
    rw [real_inner_smul_left,inner_sub_left,real_inner_comm ξ v,real_inner_comm ξ u]
    ring
  simp_rw [e,disk_cos, integral_const_mul]
  have he := disk_cos ξ (2*π*r) 0
  simp only [add_zero,cos_zero,mul_one] at he
  rw [he,neg_mul,← W_abs (-_), abs_neg, W_abs,show 2*π*r*‖ξ‖ = r*(2*π*‖ξ‖) by ring,sq]

end YongLi
