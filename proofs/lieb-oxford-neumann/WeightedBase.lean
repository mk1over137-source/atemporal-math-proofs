-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import Mathlib

@[expose] public section

/-! # Displaced spheres in finite-dimensional real space -/

noncomputable section

namespace Weighted

open Set
open scoped InnerProductSpace

/-- Ambient space of the two-obstacle problem. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Axial order on every sphere about a point of the segment from `-t • e` to `r • e`. -/
def Ordered {n : ℕ} (r t : ℝ) (e : Space n) (u : Space n → ℝ) : Prop :=
  ∀ c ∈ Icc (-t) r, ∀ x y : Space n, ‖x - c • e‖ = ‖y - c • e‖ →
    ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ → u y ≤ u x

open MeasureTheory

/-- Translation followed by an isometry. Adapted from Neumann's HeatOrder. -/
theorem double_integral {n : ℕ} (R : Space n ≃ₗᵢ[ℝ] Space n) (p : Space n)
    (f : Space n → ℝ) (hf : Integrable f) :
    Integrable (fun a : Space n => f (p+a) + f (p+R a)) ∧
    (∫ a : Space n, (f (p+a) + f (p+R a))) = 2 * ∫ a, f a := by
  have hm := (measurePreserving_add_left volume p)
  have hi : Integrable (fun a => f (p+a)) := (hm.integrable_comp hf.1).mpr hf
  have hj : Integrable (fun a => f (p+R a)) :=
    (R.measurePreserving.integrable_comp hi.1).mpr hi
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj, R.measurePreserving.integral_comp
    R.toHomeomorph.measurableEmbedding (fun x => f (p+x)), integral_add_left_eq_self,
    two_mul]

end Weighted
