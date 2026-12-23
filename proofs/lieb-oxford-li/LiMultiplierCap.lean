module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierSection
public import LiJensenScale

@[expose] public section

/-! The exact fraction used in the numerical integration is a lower
bound for every overlap in the retained parameter rectangle. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid

/-- In normalized spatial units a ball of nonnegative radius has volume equal to the cube of
its radius. -/
theorem raw_ball (x : R3) {r : ℝ} (hr : 0 ≤ r) : raw.space.real (ball x r) = r^3 := by
  rw [← Neumann.Endpoint.charge_volume]
  exact Neumann.Endpoint.Pair.volume_ball x hr

/-- Every ball has finite normalized measure. -/
theorem raw_ball_finite (x : R3) (r : ℝ) : ν (ball x r) ≠ ⊤ := by
  rw [Y.raw_space_eq,smul_apply,smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- For center separation at most two, the cap fraction times the smaller ball volume bounds
the overlap below. -/
theorem spatial_cap (x : R3) (hx : ‖x‖ ≤ 2) {θ a : ℝ}
    (ht : θ ∈ Icc (2/B) 1) (ha : a ∈ Icc (9/50:ℝ) (4/7)) :
    (a*θ)^3 * cap θ a ≤ raw.space.real (ball 0 ((B-a)*θ) ∩ ball x (a*θ)) := by
  have ht' : 0 < θ := lt_of_lt_of_le (by norm_num [B]) ht.1
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have h1 : 2 ≤ (B-a)*θ+a*θ := by
    linarith only [(div_le_iff₀ (by norm_num [B] : 0 < B)).mp ht.1]
  have h2 : (B-a)*θ-a*θ = θ*(B-2*a) := by ring
  have h3 : a*θ ≤ (B-a)*θ :=
    mul_le_mul_of_nonneg_right (by unfold B; linarith [ha.2]) ht'.le
  unfold LiMass.Grid.cap
  split
  next h =>
    have he : ball x (a*θ) ⊆ ball (0:R3) ((B-a)*θ) := by
      intro y hy
      rw [mem_ball,dist_zero_right]
      rw [mem_ball,dist_eq_norm] at hy
      linarith only [norm_sub_norm_le y x, hy, hx, h2,h]
    rw [inter_eq_self_of_subset_right he,raw_ball _ (by positivity),mul_one]
  next h =>
    refine le_trans ?_ (lens_lower (by positivity) h1 (by linarith) h3 x hx)
    apply le_of_eq
    field_simp
    ring

end YongLi
