/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportNormalized

/-! A nearest point for the three-level diagonal in the full complex null cone. -/

@[expose] public section

open scoped InnerProductSpace
namespace ThreeLabel.Ternary
noncomputable section

/-- Delete the constant component on the binary cube, retaining the singleton. -/
def nearest : Tensor := fun i j k =>
  diagonalTensor i j k -
    if i ≠ Fin.last 2 ∧ j ≠ Fin.last 2 ∧ k ≠ Fin.last 2 then 1 / 4 else 0

/-- The binary Hadamard with a phase chosen to keep the entries rational over i. -/
private def basis : M3 :=
  let h := (1 + Complex.I) / 2
  !![h, h, 0; h, -h, 0; 0, 0, 1]

/-- Put the singleton first in the last leg. -/
private def lastBasis : M3 :=
  let h := (1 + Complex.I) / 2
  !![0, 0, 1; h, h, 0; h, -h, 0]

private theorem basis_mem : basis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Fin.sum_univ_succ,
      Complex.star_def, map_ofNat] <;> ring_nf <;> norm_num

private theorem lastBasis_mem : lastBasis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lastBasis, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Fin.sum_univ_succ,
      Complex.star_def, map_ofNat] <;> ring_nf <;> norm_num

private theorem move_nearest (A B C : M3) (i j k : Fin 3) :
    move A B C nearest i j k = A i 0 * B j 0 * C k 0 + A i 1 * B j 1 * C k 1 +
      A i 2 * B j 2 * C k 2 -
        (A i 0 + A i 1) * (B j 0 + B j 1) * (C k 0 + C k 1) / 4 := by
  have h₀ : (0 : Fin 3) ≠ 2 := by decide
  have h₁ : (1 : Fin 3) ≠ 2 := by decide
  simp [move, nearest, diagonalTensor, Fin.sum_univ_succ, h₀, h₁, h₁.symm]
  ring

/-- The transformed tensor has a binary W block and a singleton. -/
theorem nearest_mem : nearest ∈ nullCone := by
  apply null_of_pattern
  refine Or.inl (Or.inl ⟨⟨basis, basis_mem⟩, ⟨basis, basis_mem⟩,
    ⟨lastBasis, lastBasis_mem⟩, ?_⟩)
  intro i j k h
  rw [move_nearest]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [basis, lastBasis, Fin.ext_iff] at h ⊢
  ring

/-- Exactly eight entries change, each by a quarter. -/
theorem nearest_error : energy (diagonalTensor - nearest) = 1 / 2 := by
  norm_num [energy, nearest, Fin.sum_univ_succ, Fin.ext_iff, norm_div, Complex.norm_ofNat]

/-- The lower bound is attained in the full complex null cone. -/
theorem distance_exact :
    Metric.infDist (vectorize diagonalTensor) frobeniusCone ^ 2 = 1 / 2 := by
  refine le_antisymm ?_ distance_lower
  have h : vectorize nearest ∈ frobeniusCone := ⟨nearest, nearest_mem, rfl⟩
  exact (pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem h) 2).trans_eq
    ((dist_sq_vectorize diagonalTensor nearest).trans nearest_error)

private theorem scaled_error :
    dist ghz ((Real.sqrt 3 : ℂ)⁻¹ • vectorize nearest) ^ 2 = 1 / 6 := by
  rw [ghz, dist_eq_norm, ← smul_sub, norm_smul, mul_pow, ← dist_eq_norm, dist_sq_vectorize,
    nearest_error, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Squared distance for the normalized three-level state. -/
theorem normalized_distance_exact : Metric.infDist ghz frobeniusCone ^ 2 = 1 / 6 := by
  refine le_antisymm ?_ normalized_distance_lower
  have h : vectorize nearest ∈ frobeniusCone := ⟨nearest, nearest_mem, rfl⟩
  have h' := smul_mem_frobeniusCone (Real.sqrt 3 : ℂ)⁻¹ h
  refine (pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem h') 2).trans_eq
    scaled_error

/-- A unit null tensor attains the squared overlap bound. -/
theorem fidelity_attained :
    ∃ Y ∈ frobeniusCone, ‖Y‖ = 1 ∧ ‖⟪ghz, Y⟫_ℂ‖ ^ 2 = 5 / 6 := by
  let X := (Real.sqrt 3 : ℂ)⁻¹ • vectorize nearest
  have hx : X ∈ frobeniusCone :=
    smul_mem_frobeniusCone _ ⟨nearest, nearest_mem, rfl⟩
  have e : dist ghz X ^ 2 = 1 / 6 := scaled_error
  have hn : ‖X‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h, dist_zero_right, norm_ghz] at e
    norm_num at e
  let z : ℂ := (‖X‖ : ℂ)⁻¹
  have hz : ‖z‖ = ‖X‖⁻¹ := by simp [z]
  have hu : ‖z • X‖ = 1 := by rw [norm_smul, hz, inv_mul_cancel₀ hn]
  have hy := smul_mem_frobeniusCone z hx
  refine ⟨_, hy, hu, le_antisymm (fidelity_upper hy hu) ?_⟩
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_ghz, RCLike.re_to_complex] at e
  rw [inner_smul_right, norm_mul, hz, mul_pow, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_ne_zero hn)]
  have hs : (⟪ghz, X⟫_ℂ).re ^ 2 ≤ ‖⟪ghz, X⟫_ℂ‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have he : (⟪ghz, X⟫_ℂ).re = (5 / 6 + ‖X‖ ^ 2) / 2 := by linarith only [e]
  rw [he] at hs
  nlinarith only [hs, sq_nonneg (‖X‖ ^ 2 - 5 / 6)]

end
end ThreeLabel.Ternary
