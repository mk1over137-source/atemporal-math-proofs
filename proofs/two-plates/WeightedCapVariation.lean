-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedValue
public import WeightedEquation

@[expose] public section

/-! # One-sided variation of the weighted obstacle minimum -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {D : Domain n} {P : Profiles} {K : ℝ≥0}
  {u : Space n → ℝ} {p q : Space n}

variable {J : ℝ≥0} {v : Space n → ℝ}

private theorem dual_variation (A B : Space n →L[ℝ] ℝ) (t : ℝ) :
    ‖A + t • B‖ ^ 2 - ‖A‖ ^ 2 - t ^ 2 * ‖B‖ ^ 2 = 2 * t * pairGrad A B := by
  let e := (InnerProductSpace.toDual ℝ (Space n)).symm
  rw [← e.norm_map (A + t • B), map_add, map_smul, norm_add_sq_real,
    real_inner_smul_right, norm_smul, e.norm_map, e.norm_map, Real.norm_eq_abs,
    mul_pow, sq_abs, InnerProductSpace.toDual_symm_apply, pairGrad]
  ring

private theorem cap_trial_lip (hu : LipschitzWith K u) (hv : LipschitzWith J v) (t : ℝ) :
    LipschitzWith (K + ‖t‖₊ * J) (u + t • v) :=
  hu.add ((lipschitzWith_smul t).comp hv)

/-- The integral on the right is a difference of three integrable energies. -/
private theorem energy_variation (D : Domain n) (hu : LipschitzWith K u)
    (hv : LipschitzWith J v) (t : ℝ) :
    energy D.w (u + t • v) - energy D.w u - t ^ 2 * energy D.w v =
      2 * t * ∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ v x) := by
  have hi := energy_int D.int (cap_trial_lip hu hv t)
  have hj := energy_int D.int hu
  have hk := (energy_int D.int hv).const_mul (t ^ 2)
  have hij := integral_sub (hi.sub hj) hk
  simp only [Pi.sub_apply] at hij
  unfold energy
  rw [← integral_const_mul, ← integral_sub hi hj, ← hij,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt] with x hx hy
  simp only [fderiv_add hx (hy.const_smul t), fderiv_const_smul_field,
    Pi.smul_apply]
  linear_combination D.w x * dual_variation (fderiv ℝ u x) (fderiv ℝ v x) t

/-- A direction admitting sufficiently small positive perturbations has
nonnegative first variation, with no gradient restriction on the trials. -/
theorem Minimizes.first_variation (hm : Minimizes P D p q u (fderiv ℝ u))
    (hu : LipschitzWith K u) (hv : LipschitzWith J v)
    (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible P D p q (u + t • v)) :
    0 ≤ ∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ v x) := by
  let I := ∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ v x)
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ 2 * I + t * energy D.w v := by
    filter_upwards [hf, self_mem_nhdsWithin] with t ht ht'
    have htrial := le_trial (h1_lipschitz D (cap_trial_lip hu hv t)) ht
    have hn : 0 ≤ energy D.w (u + t • v) :=
      integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
    have he : energy D.w u ≤ energy D.w (u + t • v) :=
      (ENNReal.ofReal_le_ofReal_iff hn).mp (hm.2.2.le.trans htrial)
    apply nonneg_of_mul_nonneg_left _ (show 0 < t from ht')
    unfold I
    linarith only [he, energy_variation D hu hv t]
  have ht : Tendsto (fun t : ℝ => 2 * I + t * energy D.w v) (𝓝[>] 0)
      (𝓝 (2 * I + 0 * energy D.w v)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  have he := ge_of_tendsto ht h
  change 0 ≤ I
  linarith only [he]

end Weighted
