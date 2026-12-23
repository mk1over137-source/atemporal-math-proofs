-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothMoment

@[expose] public section

/-! # The exact Gaussian covariance by differentiating the moment generating function -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open ProbabilityTheory

private theorem second_exp (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 * a)) 0 = 2 * a := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 * a))
      (Real.exp (t ^ 2 * a) * (2 * t * a)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).mul_const a).exp
  have hd := (h 0).mul (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const a)
  rw [iteratedDeriv_succ', show deriv (fun t : ℝ => Real.exp (t ^ 2 * a)) =
    (fun t => Real.exp (t ^ 2 * a) * (2 * t * a)) from funext fun t => (h t).deriv]
  simpa [Pi.mul_def] using hd.deriv

private theorem heat_second (A : Space n →L[ℝ] ℝ) :
    (∫ z : Space n, heatDensity n 1 ‖z‖ * (A z)^2) = 2 * ‖A‖^2 := by
  let p := (InnerProductSpace.toDual ℝ (Space n)).symm A
  let d := fun z : Space n => ENNReal.ofReal (heatDensity n 1 ‖z‖)
  have hd : Measurable d := by unfold d heatDensity; fun_prop
  have ht : ∀ᵐ z, d z < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have he (z : Space n) : (d z).toReal = heatDensity n 1 ‖z‖ :=
    ENNReal.toReal_ofReal (heatDensity_nonneg _ one_pos _)
  have hs (t : ℝ) (z : Space n) : ⟪t • p,z⟫_ℝ = t * A z := by
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have h : integrableExpSet A (volume.withDensity d) = univ := by
    refine eq_univ_of_forall fun t => (integrable_withDensity_iff hd ht).mpr ?_
    simpa only [hs, he, mul_comm] using (heat_mgf (t • p)).1
  have hm : mgf A (volume.withDensity d) = fun t => Real.exp (t ^ 2 * ‖A‖ ^ 2) := by
    funext t
    rw [mgf, integral_withDensity_eq_integral_toReal_smul hd ht]
    simpa only [he, smul_eq_mul, hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show ‖p‖ = ‖A‖ from LinearIsometryEquiv.norm_map _ _] using (heat_mgf (t • p)).2
  have h0 : 0 ∈ interior (integrableExpSet A (volume.withDensity d)) := by simp [h]
  have ha := (iteratedDeriv_mgf_zero h0 2).symm
  rw [hm, second_exp, integral_withDensity_eq_integral_toReal_smul hd ht] at ha
  simpa only [he, smul_eq_mul, Pi.pow_apply] using ha

private theorem heat_second_int (A : Space n →L[ℝ] ℝ) :
    Integrable (fun z : Space n => heatDensity n 1 ‖z‖ * (A z)^2) := by
  refine ((heatDensity_second_int n).const_mul (‖A‖ ^ 2)).mono' ?_ (.of_forall fun z => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold heatDensity
    fun_prop
  · have hn := heatDensity_nonneg n one_pos ‖z‖
    rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _)), ← sq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (A.le_opNorm z) 2) hn).trans_eq (by ring)

/-- Polarization of the second moment of the heat kernel at time one. -/
theorem heat_covariance (A B : Space n →L[ℝ] ℝ) :
    (∫ z : Space n, heatDensity n 1 ‖z‖ * (A z * B z)) =
      2 * A ((InnerProductSpace.toDual ℝ (Space n)).symm B) := by
  have h (z : Space n) : heatDensity n 1 ‖z‖ * (A z * B z) =
      (heatDensity n 1 ‖z‖ * ((A + B) z) ^ 2 - heatDensity n 1 ‖z‖ * ((A - B) z) ^ 2) / 4 := by
    change _ = (heatDensity n 1 ‖z‖ * (A z + B z)^2 - heatDensity n 1 ‖z‖ * (A z - B z)^2) / 4
    ring
  simp_rw [h]
  rw [integral_div, integral_sub (heat_second_int _) (heat_second_int _),
    heat_second, heat_second]
  let R := (InnerProductSpace.toDual ℝ (Space n)).symm
  rw [← R.norm_map (A + B), ← R.norm_map (A - B), map_add, map_sub,
    norm_add_sq_real, norm_sub_sq_real, InnerProductSpace.toDual_symm_apply]
  ring

end Weighted
