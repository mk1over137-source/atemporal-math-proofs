module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiFlagVolumeBase

@[expose] public section

/-!
Differentiate the radial parametrization and apply the change of variables formula away from
the apex.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- Continuous linear map represented by the Jacobian matrix of the radial chart. -/
def chartJac (v : Coord) : Coord →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![1-v 1,-v 0,0; v 1-v 2,v 0,-v 0; v 2,0,v 0])

/-- The determinant depends only on the radius and equals its square. -/
theorem chartJac_det (v : Coord) : (chartJac v).det = (v 0)^2 := by
  change LinearMap.det (Matrix.mulVecLin !![1-v 1,-v 0,0; v 1-v 2,v 0,-v 0; v 2,0,v 0]) = _
  rw [← LinearMap.det_toMatrix',Matrix.toMatrix'_mulVecLin]
  exact barycentric_determinant _ _ _

/-- The matrix defining the radial Jacobian represents the Fréchet derivative of the chart. -/
theorem chart_derivative (v : Coord) : HasFDerivAt chart (chartJac v) v := by
  have hd (i : Fin 3) := hasFDerivAt_apply (𝕜:=ℝ) (F':= fun _ : Fin 3 => ℝ) i v
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hd 0).mul ((hd 1).const_sub 1)).congr_fderiv ?_
    ext w
    simp [chartJac,dotProduct,Fin.sum_univ_succ]
    ring
  · refine ((hd 0).mul ((hd 1).sub (hd 2))).congr_fderiv ?_
    ext w
    simp [chartJac,dotProduct,Fin.sum_univ_succ]
    ring
  · refine ((hd 0).mul (hd 2)).congr_fderiv ?_
    ext w
    simp [chartJac,dotProduct,Fin.sum_univ_succ]
    ring

/-- The half-open radial prism is a measurable domain. -/
theorem chart_measurable : MeasurableSet prism := by
  unfold prism
  simp only [mem_Ioc,mem_Icc,ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt
  all_goals fun_prop

/-- Integrate over the prism with the squared-radius Jacobian to recover the standard simplex
integral. -/
theorem flag_jacobian (g : Coord → ℝ) :
    (∫ v in stdFlag, g v) = ∫ v in prism, (v 0)^2*g (chart v) := by
  rw [stdFlag_split,setIntegral_congr_set (insert_ae_eq_self _ _),← chart_bijective.image_eq]
  have hf : ∀ v ∈ prism, HasFDerivWithinAt chart (chartJac v) prism v :=
    fun v _ => (chart_derivative v).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume chart_measurable
    hf chart_bijective.injOn]
  simp_rw [chartJac_det, abs_of_nonneg (sq_nonneg (_:ℝ)), smul_eq_mul]

end YongLi
