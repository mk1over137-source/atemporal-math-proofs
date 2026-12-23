/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportBound

/-! Normalization of the distance and the resulting upper bound on squared overlap. -/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
namespace ThreeLabel.Ternary
noncomputable section

/-- Scalar multiplication commutes with every orbit map, including for the zero scalar. -/
theorem smul_mem_frobeniusCone (z : ℂ) {Y : Frobenius} (hy : Y ∈ frobeniusCone) :
    z • Y ∈ frobeniusCone := by
  obtain ⟨X, hx, rfl⟩ := hy
  refine ⟨z • X, ?_, rfl⟩
  let f (T : Tensor) := z • T
  have cont : Continuous f := by unfold f; fun_prop
  have f0 : f 0 = 0 := smul_zero _
  change (0 : Tensor) ∈ closure _
  rw [← f0]
  apply map_mem_closure cont hx
  rintro _ ⟨A, B, C, ha, hb, hc, rfl⟩
  refine ⟨A, B, C, ha, hb, hc, ?_⟩
  funext i j k
  simp only [f, move, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The normalized three-level GHZ vector. -/
def ghz : Frobenius := (Real.sqrt 3 : ℂ)⁻¹ • vectorize diagonalTensor

/-- The normalization is with respect to the Frobenius norm. -/
theorem norm_ghz : ‖ghz‖ = 1 := by
  have h : ‖vectorize diagonalTensor‖ ^ 2 = 3 := by
    have he := dist_sq_vectorize diagonalTensor 0
    rw [show vectorize 0 = 0 from rfl, dist_zero_right, sub_zero] at he
    rw [he]
    have entry (i j k : Fin 3) :
        ‖diagonalTensor i j k‖ ^ 2 = if i = j then if j = k then (1 : ℝ) else 0 else 0 := by
      simp only [diagonalTensor, ite_and]
      split_ifs <;> simp
    norm_num [energy, entry, Finset.sum_ite_irrel]
  have hn := congrArg Real.sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at hn
  rw [ghz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hn, inv_mul_cancel₀ (by positivity)]

/-- The squared Frobenius distance from the normalized state to the full cone. -/
theorem normalized_distance_lower : 1 / 6 ≤ Metric.infDist ghz frobeniusCone ^ 2 := by
  apply (Real.sqrt_le_iff.mp _).2
  refine (Metric.le_infDist ⟨0, zero_mem_frobeniusCone⟩).mpr fun Y hy => ?_
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
  let z : ℂ := Real.sqrt 3
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h := distance_lower.trans (pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (smul_mem_frobeniusCone z hy)) 2)
  have he : vectorize diagonalTensor - z • Y = z • (ghz - Y) := by
    rw [smul_sub, show ghz = z⁻¹ • vectorize diagonalTensor from rfl, smul_inv_smul₀ hz]
  rw [dist_eq_norm, he, norm_smul, mul_pow, show ‖z‖ ^ 2 = 3 by
    rw [show z = (Real.sqrt 3 : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num)]] at h
  rw [dist_eq_norm]
  linarith only [h]

/-- Squared overlap with any unit null tensor is at most five sixths. -/
theorem fidelity_upper {Y : Frobenius} (hy : Y ∈ frobeniusCone) (hu : ‖Y‖ = 1) :
    ‖⟪ghz, Y⟫_ℂ‖ ^ 2 ≤ 5 / 6 := by
  have h := normalized_distance_lower.trans (pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (smul_mem_frobeniusCone (conj ⟪ghz, Y⟫_ℂ) hy)) 2)
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), inner_smul_right, mul_comm (conj _),
    Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    norm_smul, RCLike.norm_conj, hu, norm_ghz] at h
  linarith only [h]

end
end ThreeLabel.Ternary
