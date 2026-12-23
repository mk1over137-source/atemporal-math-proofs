module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FluxProfile
public import DipoleVolume

@[expose] public section

/-!
# Exact first moment of the signed volume source

The spherical average of the squared projection is one third of the
squared vector norm. The remaining radial integral is a single power.
-/

open Metric Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)
variable {h : ℝ}

private theorem projected_density (n : ℕ) (a : V) (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    3*t^2 * (⨍ ω : Ω, testDensity n h a (t • ω.val) * ⟪a,t • ω.val⟫ ∂σ) =
      (Iio h).indicator (fun r => (3*((n:ℝ)+5)*‖a‖^2/(h^2*h^n))*r^(n+4)) t := by
  have hn (ω : Ω) : ‖t • ω.val‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp ω.2,mul_one]
  by_cases ht' : t < h
  · have he (ω : Ω) :
        testDensity n h a (t • ω.val) * ⟪a,t • ω.val⟫ =
          (((n:ℝ)+5)*(3*h^3/h^5)*(t/h)^n*t^2) * ⟪a,ω.val⟫^2 := by
      rw [testDensity, hn, ite_eq_left ht', fluxS, max_eq_left ht'.le,
        min_eq_right ht'.le, real_inner_smul_right]
      ring
    have hm := dipole_second_moment a
    rw [average_eq, smul_eq_mul] at hm
    simp only [he, average_eq, smul_eq_mul, integral_const_mul, mul_left_comm
      (Measure.real σ univ)⁻¹ _ (∫ ω : Ω, ⟪a,ω.val⟫^2 ∂σ), hm,
      indicator_of_mem (show t ∈ Iio h from ht'), div_pow, pow_add]
    field_simp
  · simp [testDensity,hn,ht',indicator]

/-- The moment is independent of the power used to spread the source. -/
theorem density_moment (n : ℕ) (a : V) (hh : 0 < h) :
    (∫ x in ball (0:V) h, testDensity n h a x * ⟪a,x⟫) =
      4*Real.pi*h^3*‖a‖^2 := by
  have hi := density_integrable (g := fun x => ⟪a,x⟫) n a hh (by fun_prop)
  have hv := packVolume_polar hi
  have hr : (∫ t in Ioi (0:ℝ), 3*t^2 *
      (⨍ ω : Ω, testDensity n h a (t • ω.val) * ⟪a,t • ω.val⟫ ∂σ)) =
      3*h^3*‖a‖^2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => projected_density n a hh ht),
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const_mul, integral_pow]
    rw [zero_pow (by omega),sub_zero, show n+4+1 = n+5 by omega, pow_add, Nat.cast_add,
      Nat.cast_ofNat, show (n:ℝ)+4+1 = n+5 by ring]
    field_simp
  rw [hr, packVolume, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)] at hv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · field_simp at hv
    linarith
  · intro x hx
    simp only [mem_ball_zero_iff] at hx
    simp [testDensity,hx]

end Neumann
