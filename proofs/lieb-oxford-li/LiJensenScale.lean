module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
public import LiJensenBase

@[expose] public section

/-!
Volume and radius substitutions used to move between a variable ball and the unit ball.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Translate and dilate the unit ball, obtaining the cube of the radius as volume factor. -/
theorem disk_scale (f : R3 → ℝ) (x : R3) {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball x r, f z ∂ν) = r^3 * ∫ z, f (x + r • z) ∂disk := by
  rw [disk,Y.raw_space_eq,Measure.restrict_smul,Measure.restrict_smul,
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul]
  rw [show (∫ z in Metric.ball x r, f z) =
      r^3 * ∫ z in Metric.ball (0:R3) 1, f (x+r • z) from OneSided.A.ballMass_unit f x hr]
  ring

/-- A positive dilation preserves the positive half-line and contributes its linear factor to
the integral. -/
theorem positive_stretch {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), g r) = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal a * g (a*t) := by
  have him : (fun t => a*t) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact mul_pos ha hs
    · intro ht
      exact ⟨t/a, div_pos ht ha, mul_div_cancel₀ t ha.ne'⟩
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t => a*t) a (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
  have hm : MonotoneOn (fun t => a*t) (Ioi (0:ℝ)) :=
    fun _ _ _ _ hab => mul_le_mul_of_nonneg_left hab ha.le
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hm g
  rwa [him] at h

end YongLi
