module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import LiSimplexIntegral

@[expose] public section

/-!
# Restricting the simplex to the unit ball

Radial integration reduces the volume comparison to the cube of the ray cutoff.
The Gram estimate then permits the uniform comparison in `gram_fraction`.
-/

open Set MeasureTheory
noncomputable section
namespace LiSimplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point on the opposite face specified by triangular coordinates `t, u`. -/
def face (a b c : E) (t u : ℝ) := (1-t) • a + (t-u) • b + u • c

/-- Largest admissible radial parameter on the ray through the given face point. -/
def stop (a b c : E) (t u : ℝ) := 1 / max 1 ‖face a b c t u‖

/-- The upper endpoint of the radial integral simultaneously imposes the
barycentric cutoff and the unit ball cutoff. -/
theorem stop_iff (a b c : E) (t u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ stop a b c t u ↔ r ≤ 1 ∧ ‖r • face a b c t u‖ ≤ 1 := by
  unfold stop
  rw [le_div_iff₀ (by positivity), mul_max_of_nonneg _ _ hr, mul_one, max_le_iff,
    norm_smul, Real.norm_of_nonneg hr]

/-- Write the radial integrand as the cube of a reciprocal square root. -/
theorem radial_eq (t u : ℝ) :
    radial t u = (1 / Real.sqrt (1+shift t u))^3 := by
  have h : 0 ≤ 1+shift t u := by unfold shift; positivity
  rw [radial, Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_mul_natCast h, Real.rpow_neg h]
  norm_num

/-- The denominator of the radial cutoff is bounded below by one. -/
theorem stop_continuous (a b c : E) : Continuous (stop a b c).uncurry := by
  unfold stop Function.uncurry face
  apply Continuous.div₀
  · exact continuous_const
  · fun_prop
  · intro x
    positivity

/-- The Gram lower bound controls the cube of each admissible radial cutoff. -/
theorem stop_le {a b c : E}
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x+y+z)^2 + (y+z)^2/3 + z^2/6 ≤ ‖x • a + y • b + z • c‖^2)
    {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 t) :
    (stop a b c t u)^3 ≤ radial t u := by
  have hg := h (1-t) (t-u) u (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2) hu.1
  have hs : 1 + shift t u ≤ ‖face a b c t u‖^2 := by
    unfold shift face
    linarith only [hg]
  have hl : Real.sqrt (1+shift t u) ≤ max 1 ‖face a b c t u‖ :=
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hs⟩).trans (le_max_right _ _)
  rw [radial_eq]
  unfold stop
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by unfold shift; positivity) hl) _

/-- The radial density integrates to the cube of the upper endpoint. -/
theorem radial_integral (l : ℝ) : (∫ r in (0:ℝ)..l, 3*r^2) = l^3 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) l, HasDerivAt (fun r : ℝ => r^3) (3*x^2) x := by
    intro x _
    simpa using hasDerivAt_pow 3 x
  have hc : Continuous (fun r : ℝ => 3*r^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  norm_num

/-- Determinant of the derivative matrix of
(r,t,u) ↦ (r(1-t),r(t-u),ru). -/
theorem barycentric_determinant (r t u : ℝ) :
    Matrix.det !![1-t, -r, 0; t-u, r, -r; u, 0, r] = r^2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Without the ball restriction the normalized radial integral is one. -/
theorem normalized :
    average (fun _ _ => ∫ r in (0:ℝ)..1, 3*r^2) = 1 := by
  simp only [average, radial_integral, one_pow, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]
  rw [integral_id]
  norm_num

/-- The barycentric integral, with density 6 r² on
0 ≤ u ≤ t ≤ 1 and 0 ≤ r ≤ 1, restricted to rays inside the unit ball.
This statement does not assert the change of variables for an ambient polytope. -/
theorem gram_fraction {a b c : E}
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x+y+z)^2 + (y+z)^2/3 + z^2/6 ≤ ‖x • a + y • b + z • c‖^2) :
    average (fun t u => ∫ r in (0:ℝ)..stop a b c t u, 3*r^2) < 0.78 := by
  simp_rw [radial_integral]
  have hc : Continuous (fun t u => (stop a b c t u)^3).uncurry := (stop_continuous a b c).pow 3
  exact (average_mono hc radial_continuous (fun _ ht _ hu => stop_le h ht hu)).trans_lt fraction

end LiSimplex
