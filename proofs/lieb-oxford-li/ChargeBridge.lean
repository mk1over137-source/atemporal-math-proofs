module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import ChargeBounds
public import LO_T2O_Statement

@[expose] public section

/-! The two fixed-charge estimates with exactly the averaging deficit
and measure used by the smooth-law screening estimate. -/
open LiebOxford LiebOxford.Blueprint.C0 LiebOxford.Blueprint.T2O
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace Neumann.Endpoint

theorem charge_bounds {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hm : 1 ≤ raw.mass h) :
    Q * raw.power h - P * oEulerDeficit h ≤ mass4 (raw.r h u) ∧
    radiusEnergy (raw.r h u) ≤ G * oEulerDeficit h :=
  charge_bounds_raw hh hm

end Neumann.Endpoint
