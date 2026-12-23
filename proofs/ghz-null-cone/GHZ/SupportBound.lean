/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportForward
public import GHZ.SupportReverse
public import GHZ.SupportMetric

/-! The three-level support equivalence and the unnormalized Frobenius distance bound. -/

@[expose] public section

namespace ThreeLabel.Ternary
noncomputable section

/-- Section 2 in both directions. The pattern allows any of the six factor orders. -/
theorem support_reduction (X : Tensor) : X ∈ nullCone ↔ Pattern X :=
  ⟨pattern_of_null, null_of_pattern⟩

/-- The squared error is at least one half for every tensor in the orbit-closure cone. -/
theorem null_energy {X : Tensor} (h : X ∈ nullCone) :
    1 / 2 ≤ energy (diagonalTensor - X) :=
  pattern_energy ((support_reduction X).mp h)

/-- The 27 amplitudes with the Frobenius norm. -/
abbrev Frobenius := EuclideanSpace ℂ (Fin 3 × Fin 3 × Fin 3)

/-- Coordinatewise convergence in the orbit argument is Euclidean convergence. -/
def vectorize : Tensor ≃ₜ Frobenius where
  toFun X := WithLp.toLp 2 (fun p => X p.1 p.2.1 p.2.2)
  invFun Y i j k := Y (i, j, k)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    exact PiLp.continuous_apply 2 _ (i, j, k)

/-- The null cone in the same Euclidean space as the diagonal tensor. -/
def frobeniusCone : Set Frobenius := vectorize '' nullCone

/-- The squared Euclidean distance is the sum of the 27 squared errors. -/
theorem dist_sq_vectorize (X Y : Tensor) :
    dist (vectorize X) (vectorize Y) ^ 2 = energy (X - Y) := by
  simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- The infimum is over a nonempty set, since the zero tensor is fixed. -/
theorem zero_mem_frobeniusCone : (0 : Frobenius) ∈ frobeniusCone :=
  ⟨0, null_of_pattern (Or.inl (Or.inl (reducible_of_fits (by intro i j k _; rfl)))), rfl⟩

/-- Pass to the infimum without assuming a nearest point exists. -/
theorem distance_lower :
    1 / 2 ≤ Metric.infDist (vectorize diagonalTensor) frobeniusCone ^ 2 := by
  apply (Real.sqrt_le_iff.mp _).2
  refine (Metric.le_infDist ⟨0, zero_mem_frobeniusCone⟩).mpr ?_
  rintro _ ⟨X, hx, rfl⟩
  exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, (null_energy hx).trans_eq
    (dist_sq_vectorize diagonalTensor X).symm⟩

end
end ThreeLabel.Ternary
