-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Weighted Dirichlet integral and one obstacle -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- Weighted Dirichlet integral. The weight incorporates the domain indicator. -/
def energy (w u : Space n → ℝ) : ℝ :=
  ∫ x, w x * ‖fderiv ℝ u x‖ ^ 2

/-- Quadratic penalty for a single lower obstacle. Negate both data for an upper obstacle. -/
def loss (w : Space n → ℝ) (L : ℝ → ℝ) (p : Space n) (u : Space n → ℝ) : ℝ :=
  ∫ x, w x * (max (L ‖x - p‖ - u x) 0) ^ 2

variable {w u : Space n → ℝ} {L : ℝ → ℝ} {B : ℝ}

theorem weight_mul_continuous (hi : Integrable w) (hb : ∀ x, B ≤ ‖x‖ → w x = 0)
    {f : Space n → ℝ} (hf : Continuous f) : Integrable (fun x => w x * f x) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) B).exists_bound_of_continuousOn
    hf.continuousOn
  refine (hi.norm.mul_const C).mono' (hi.1.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rcases le_total B ‖x‖ with hx|hx
  · simp [hb x hx]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x (mem_closedBall_zero_iff.mpr hx)) (norm_nonneg _)

theorem loss_integrable (hi : Integrable w) (hb : ∀ x, B ≤ ‖x‖ → w x = 0)
    (hL : Continuous L) (hu : Continuous u) (p : Space n) :
    Integrable (fun x => w x * (max (L ‖x - p‖ - u x) 0) ^ 2) :=
  weight_mul_continuous hi hb (by fun_prop)

theorem energy_int {K : ℝ≥0} {f : Space n → ℝ}
    (hi : Integrable w) (hf : LipschitzWith K f) :
    Integrable (fun x => w x * ‖fderiv ℝ f x‖ ^ 2) := by
  refine (hi.norm.mul_const ((K : ℝ) ^ 2)).mono'
    (hi.1.mul ((measurable_fderiv ℝ f).norm.pow_const (2 : ℕ)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf) 2) (norm_nonneg _)

end Weighted
