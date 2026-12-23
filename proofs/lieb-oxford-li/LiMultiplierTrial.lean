module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiTail

@[expose] public section

/-!
Maximize the quadratic trial on the unit interval by clipping its stationary point. This gives
an explicit choice throughout the parameter rectangle.
-/

open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Trial parameter obtained by clipping the stationary point to the unit interval. -/
def optL (z θ a : ℝ) :=
  min 1 (max 0 ((1-θ^3-θ^2*Real.sqrt (B/a^3)*z)*a^3/(3/4)))

/-- Optimized trial multiplied by the density factor for integration. -/
def H (z θ a : ℝ) := factor θ a * trial θ a (optL z θ a) z

/-- The clipped choice is feasible for all real inputs. -/
theorem optL_range (z θ a : ℝ) : optL z θ a ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- When the cell scale is positive, the clipped choice dominates every feasible trial. -/
theorem optL_trial (z θ : ℝ) {a : ℝ} (ha : 0 < a)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    trial θ a l z ≤ trial θ a (optL z θ a) z := by
  unfold trial optL
  generalize 1-θ^3-θ^2*Real.sqrt (B/a^3)*z = g
  let p := g*a^3/(3/4)
  change 2*l*g - l^2*(3/4)/a^3 ≤ 2*min 1 (max 0 p)*g - (min 1 (max 0 p))^2*(3/4)/a^3
  have hd : (min 1 (max 0 p)-p)^2 ≤ (l-p)^2 := by
    rcases le_total p 0 with h|h
    · rw [max_eq_left h,min_eq_right zero_le_one]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right hl _) _
    rw [max_eq_right h]
    rcases le_total p 1 with h'|h'
    · rw [min_eq_right h',sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [min_eq_left h', ← neg_sq (1-p),← neg_sq (l-p), neg_sub,neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h') (by linarith) _
  generalize min 1 (max 0 p) = m at *
  unfold p at hd
  field_simp
  linarith only [hd]

/-- The optimized trial is nonnegative by comparison with the zero trial. -/
theorem optL_nonneg (z θ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 ≤ trial θ a (optL z θ a) z := by
  simpa [trial] using optL_trial z θ ha 0 le_rfl zero_le_one

/-- On the retained rectangle the nonnegative factor preserves optimality of the clipped
choice. -/
theorem H_dominates (z : ℝ) {θ a : ℝ} (ht : θ ∈ Icc (2/B) 1)
    (ha : a ∈ Icc (9/50:ℝ) (4/7)) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    factor θ a * trial θ a l z ≤ H z θ a := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  refine mul_le_mul_of_nonneg_left (optL_trial z θ ha' l hl hl') ?_
  have h1 := (cap_bounds ht.1 ha' ha.2).1
  have h2 : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha'.le (by linarith [ha.2]))
  have h3 : 0 < B-a := by unfold B; linarith [ha.2]
  unfold factor
  positivity

end YongLi
