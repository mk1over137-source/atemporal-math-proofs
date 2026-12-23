module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiFlagVolumeBase

@[expose] public section

/-!
The same determinant and volume normalization apply to the entire flag and to its unit-ball
cut. This comparison accommodates singular spatial maps.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- Linear realization of the three flag directions in physical space. -/
def spatialFlagMap (p q r : R3) : R3 →ₗ[ℝ] R3 where
  toFun v := v 0 • p + v 1 • q + v 2 • r
  map_add' v w := by simp [add_smul];abel
  map_smul' a v := by simp [mul_smul,smul_add]

/-- Volume multiplier combining the spatial determinant and the unit convention. -/
def flagFactor (p q r : R3) : ℝ :=
  c^3 * |LinearMap.det (spatialFlagMap p q r)|

/-- The volume multiplier is nonnegative even for a singular linear map. -/
theorem flagFactor_nonneg (p q r : R3) : 0 ≤ flagFactor p q r :=
  mul_nonneg (pow_nonneg c_pos.le 3) (abs_nonneg _)

/-- Linear images have the same volume factor even for singular flags. -/
theorem flag_linear_volume (p q r : R3) {S : Set Coord} (hS : MeasurableSet S) :
    raw.space.real (flagMap p q r '' S) = flagFactor p q r * volume.real S := by
  have he : flagMap p q r '' S = spatialFlagMap p q r '' (WithLp.ofLp ⁻¹' S) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨WithLp.toLp 2 w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨WithLp.ofLp w,hw,rfl⟩
  rw [he, measureReal_def,Units.space,smul_apply,smul_eq_mul,
    Measure.addHaar_image_linearMap,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      hS.nullMeasurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  change (ENNReal.ofReal (c^3)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3),← mul_assoc]
  rfl

/-- The spatial flag volume is the common multiplier times the standard simplex volume. -/
theorem flag_volume (p q r : R3) :
    raw.space.real (flagSimplex p q r) = flagFactor p q r * volume.real stdFlag := by
  rw [flagSimplex_image,flag_linear_volume _ _ _ stdFlag_compact.measurableSet]

/-- Coefficient triples whose spatial images lie in the closed unit ball. -/
def flagCut (p q r : R3) : Set Coord := flagMap p q r ⁻¹' closedBall (0:R3) 1

/-- The cut is measurable as the preimage of a closed ball under a continuous map. -/
theorem flagCut_measurable (p q r : R3) : MeasurableSet (flagCut p q r) :=
  measurableSet_closedBall.preimage (by unfold flagMap; fun_prop)

/-- Convert the volume inside the unit ball to coefficient space with the same multiplier. -/
theorem flag_cut_volume (p q r : R3) :
    raw.space.real (flagSimplex p q r ∩ closedBall (0:R3) 1) =
      flagFactor p q r * volume.real (stdFlag ∩ flagCut p q r) := by
  rw [flagSimplex_image,← image_inter_preimage]
  exact flag_linear_volume p q r
    (stdFlag_compact.measurableSet.inter (flagCut_measurable p q r))

end YongLi
