module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Application

@[expose] public section

/-!
# The quadratic site weight

This file bounds its support radius and the normalization used in the transport estimate.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Scale factor from the site radius to the support radius of the quadratic weight. -/
def D : ℝ := Real.sqrt 2 * a

/-- Mass of the quadratic profile for unit site radius in the normalized spatial measure. -/
def κ : ℝ := 2 * D^3 / 5

/-- Truncated quadratic weight of site `x` at `y`, zero when the site radius is nonpositive. -/
def Ω (S : V → ℝ) (y x : V) : ℝ :=
  if 0 < S x then max (1 - ‖y - x‖^2/(D*S x)^2) 0 else 0

lemma D_sq : D^2 = 2*a^2 := by rw [D,mul_pow,Real.sq_sqrt (by norm_num)]
lemma D_pos : 0 < D := by unfold D a; positivity
lemma D_low : 1.41052 < D := by
  have h := D_sq
  norm_num [a] at h
  nlinarith [D_pos]
lemma D_high : D < 1.411 := by
  have h := D_sq
  norm_num [a] at h
  nlinarith [D_pos]
lemma κ_pos : 0 < κ := by
  unfold κ
  have := D_pos
  positivity
lemma κ_low : k0 < κ := by
  have h := D_sq
  norm_num [a] at h
  have he : κ^2 = 4*(D^2)^3/25 := by unfold κ; ring
  rw [h] at he
  unfold k0
  nlinarith [κ_pos]
lemma κ_high : κ < 1.13 := by
  have h := pow_lt_pow_left₀ D_high D_pos.le (by decide : 3 ≠ 0)
  unfold κ
  linarith

end Neumann.Endpoint.Transport
