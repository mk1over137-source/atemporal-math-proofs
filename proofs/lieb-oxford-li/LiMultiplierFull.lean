module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierFlat

@[expose] public section

/-! Full translation-difference energy before separating either sign. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Integrated squared translation difference including both signs of the increment. -/
def fullEnergy (B : ℝ) (h : R3 → ℝ) :=
  ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ∫⁻ ω : S,
    ENNReal.ofReal ((flat h t (x + (B*t) • ω.val) - flat h t x)^2 / t^5)
      ∂unitSphereMeasure ∂ν ∂volume

end YongLi
