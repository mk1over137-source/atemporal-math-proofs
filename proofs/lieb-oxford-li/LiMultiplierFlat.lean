module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiWeights

@[expose] public section

/-! Integrands for §3 of Li. Use the square-integrable centered field
min(t³ρ,1) in place of the constant 1 minus this field. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Density multiplied by the cube of the scale and clipped at one. -/
def flat (h : R3 → ℝ) (t : ℝ) (x : R3) := min (t^3 * h x) 1

/-- Squared positive part of a signed translation difference of the clipped field, divided by
the fifth power of the scale. -/
def dirCore (e B : ℝ) (h : R3 → ℝ) (t : ℝ) (x : R3) (ω : S) :=
  (max (e * (flat h t (x + (B*t) • ω.val) - flat h t x)) 0)^2 / t^5

/-- Integrate the directed kernel over directions, base points and all positive scales. -/
def dirEnergy (e B : ℝ) (h : R3 → ℝ) :=
  ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ∫⁻ ω : S, ENNReal.ofReal (dirCore e B h t x ω)
    ∂unitSphereMeasure ∂ν ∂volume

/-- The cube of the local weight recovers the density. -/
theorem weight_cube (hh : PositiveDensity h cap decay) (x : R3) :
    weight h x ^ 3 = h x := by
  rw [weight, ← Real.rpow_mul_natCast (hh.pos x).le]
  norm_num

/-- Rewrite the directed oscillation as a radial integral of spherical averages. -/
theorem directed_polar (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    Pdir e B h x = 3 * ∫ r in (0:ℝ)..B, r^2 *
      ∫ ω : S, dirWeight e B h x (r • ω.val) ∂unitSphereMeasure := by
  have hi := dirWeight_int hh x e hB
  rw [IntegrableOn,Y.raw_space_eq,Measure.restrict_smul,
    integrable_smul_measure Y.ofReal_c_cubed_ne_zero Y.ofReal_c_cubed_ne_top] at hi
  change (∫ u in ball (0:R3) B, dirWeight e B h x u ∂ν) = _
  rw [Y.raw_space_eq,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal Y.c_cubed_pos.le,smul_eq_mul,
    integral_ball_polar_R3 hB hi,← mul_assoc,Y.c_cubed_mul_four_pi]

end YongLi
