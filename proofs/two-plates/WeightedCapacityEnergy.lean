-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Energy bound for the limit of approximate condenser trials

Use the derivative estimate of WeightedSobolev with the two fields exchanged.
-/

noncomputable section

namespace Weighted

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

/-- An energy bound up to the graph approximation error passes to the limit. -/
theorem Condenser.energy_limit {n : ℕ} {D : Domain n} {v : Space n → ℝ}
    {G : Space n → Space n →L[ℝ] ℝ} {C : ℝ}
    (h : H1 D v G) (hw : ∀ x, D.w x ≤ 1)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (u : Space n → ℝ), LipschitzWith J u ∧
      (∫ x in ball 0 D.B, ‖fderiv ℝ u x - G x‖ ^ 2) ≤ ε ∧ energy D.w u ≤ C + ε) :
    (∫ x, D.w x * ‖G x‖ ^ 2) ≤ C := by
  let F (δ : ℝ) := (1 + δ) * (C + δ ^ 2) + (δ ^ 2 + δ)
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = C := by simp [F]
  rw [← h0]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  obtain ⟨J, u, hu, hd, he⟩ := ha (δ ^ 2) (by positivity)
  have hG := h.2.2.1
  have hv := (h1_lipschitz D hu).2.2.1
  have hi := (weighted_bound hw hG.norm.integrable_sq (fun _ => sq_nonneg _)).1
  obtain ⟨hj, hle⟩ := weighted_bound hw (hv.sub hG).norm.integrable_sq (fun _ => sq_nonneg _)
  have ha' := (energy_int D.int hu).const_mul (1 + δ)
  have hb := hj.const_mul (1 + δ⁻¹)
  have hbound := (mul_le_mul_of_nonneg_left (hle.trans hd)
    (by positivity : 0 ≤ 1 + δ⁻¹)).trans_eq (show (1 + δ⁻¹) * δ ^ 2 = δ ^ 2 + δ by field_simp)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hbound)
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha' hb]
  refine integral_mono hi (ha'.add hb) ?_
  intro x
  have hx := derivative_square hp (G x) (fderiv ℝ u x)
  rw [norm_sub_rev (G x)] at hx
  simp only [Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left hx (D.nn x)).trans_eq (by ring)

end Weighted
