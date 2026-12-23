module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiVarianceLayers

@[expose] public section

/-!
# Covariance rate

The two charge weights multiply the moments `U` and `E`. The charge variable is `s`, while the
weights take its cube root as input.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Li's upper integrand in the covariance estimate (6). -/
def rate (h : R3 → ℝ) (s : ℝ) :=
  weight (s^(1/3:ℝ))*U h s + 4/25 * A (s^(1/3:ℝ))*E h s

end LiVariance
