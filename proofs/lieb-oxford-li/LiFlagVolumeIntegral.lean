module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiFlagVolumeJacobian
public import LiFlagVolumeCoordinates

@[expose] public section

/-!
Convert the chart Jacobian into the normalized triangular average of ray integrals.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- Integrate first along a ray and then over the triangular base of the prism. -/
theorem prism_integral (g : Coord → ℝ) (hi : IntegrableOn g prism) :
    (∫ v in prism, g v) =
    ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, ∫ r in (0:ℝ)..1, g ![r,t,u] := by
  let G := prism.indicator g
  let F := fun t u : ℝ => ∫ r in (0:ℝ)..1, g ![r,t,u]
  have h1 (t u : ℝ) : (∫ r : ℝ, G ![r,t,u]) =
      (Icc (0:ℝ) 1).indicator (fun t' => (Icc (0:ℝ) t').indicator (F t') u) t := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ht]
      by_cases hu : u ∈ Icc (0:ℝ) t
      · rw [indicator_of_mem hu]
        unfold F
        rw [intervalIntegral.integral_of_le zero_le_one,← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        refine ae_of_all _ fun r => ?_
        have he : ![r,t,u] ∈ prism ↔ r ∈ Ioc (0:ℝ) 1 :=
          ⟨fun h => h.1,fun h => ⟨h,ht,hu⟩⟩
        by_cases hr : r ∈ Ioc (0:ℝ) 1
        · exact (indicator_of_mem (he.mpr hr) _).trans (indicator_of_mem hr (fun x => g ![x,t,u])).symm
        · exact (indicator_of_notMem (he.not.mpr hr) _).trans (indicator_of_notMem hr _).symm
      · rw [indicator_of_notMem hu]
        have he (r : ℝ) : G ![r,t,u] = 0 :=
          indicator_of_notMem (show ![r,t,u] ∉ prism from fun h => hu h.2.2) _
        simp_rw [he]
        exact integral_zero _ _
    · rw [indicator_of_notMem ht]
      have he (r : ℝ) : G ![r,t,u] = 0 :=
        indicator_of_notMem (show ![r,t,u] ∉ prism from fun h => ht h.2.1) _
      simp_rw [he]
      exact integral_zero _ _
  have h2 (t : ℝ) : (∫ u : ℝ, ∫ r : ℝ, G ![r,t,u]) =
      (Icc (0:ℝ) 1).indicator (fun t' => ∫ u in (0:ℝ)..t', F t' u) t := by
    simp_rw [h1]
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · simp_rw [indicator_of_mem ht]
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le ht.1]
    · simp [indicator_of_notMem ht]
  rw [← integral_indicator chart_measurable, flag_coordinates G (hi.integrable_indicator chart_measurable)]
  simp_rw [h2]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- The normalized simplex integral is the average of the radial integrals with density three
times the squared radius. -/
theorem flag_chart_integral (g : Coord → ℝ) (hi : IntegrableOn g stdFlag) :
    (6:ℝ)*(∫ v in stdFlag, g v) =
      average (fun t u => ∫ r in (0:ℝ)..1, 3*r^2*g (chart ![r,t,u])) := by
  have hf : ∀ v ∈ prism, HasFDerivWithinAt chart (chartJac v) prism v :=
    fun v _ => (chart_derivative v).hasFDerivWithinAt
  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume chart_measurable
    hf chart_bijective.injOn g).mp (hi.mono_set (by
      rw [chart_bijective.image_eq,stdFlag_split]
      exact subset_insert _ _))
  simp_rw [chartJac_det,abs_of_nonneg (sq_nonneg (_:ℝ)),smul_eq_mul] at hi'
  rw [flag_jacobian,prism_integral _ hi',LiSimplex.average]
  simp only [Matrix.cons_val_zero]
  simp_rw [mul_assoc (3:ℝ) (_^2) (g _),intervalIntegral.integral_const_mul]
  ring

end YongLi
