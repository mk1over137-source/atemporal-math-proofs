-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRelax
public import WeightedHard

@[expose] public section

/-!
# Bounded trials for relaxed competitors

The range contraction in Mohan Kolli's Neumann `PoleClip` and `PoleRigid` extends to
weighted energies by comparing directional difference quotients almost everywhere.
Projecting onto the common range fixes each feasible value on the ball.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory
open scoped Topology NNReal

variable {n : ℕ} {P : Profiles} {D : Domain n} {p q : Space n}
variable {u v : Space n → ℝ} {C l ε : ℝ}

/-- Composing with a contraction of the range decreases the energy.
The contraction itself need not be differentiable at the values of the test. -/
theorem energy_contract {J : ℝ≥0} {w : Space n → ℝ} (hi : Integrable w)
    (hw : ∀ x, 0 ≤ w x) (hv : LipschitzWith J v) {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) : energy w (φ ∘ v) ≤ energy w v := by
  have hg : LipschitzWith J (φ ∘ v) := by simpa using hφ.comp hv
  apply integral_mono_ae (energy_int hi hg) (energy_int hi hv)
  filter_upwards [hg.ae_differentiableAt, hv.ae_differentiableAt] with x dg dv
  apply mul_le_mul_of_nonneg_left _ (hw x)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  refine le_trans ?_ ((fderiv ℝ v x).le_opNorm y)
  apply le_of_tendsto_of_tendsto' (dg.hasFDerivAt.hasLineDerivAt y).tendsto_slope_zero.norm
    (dv.hasFDerivAt.hasLineDerivAt y).tendsto_slope_zero.norm
  intro t
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
      hφ.norm_sub_le (v (x + t • y)) (v x)) (norm_nonneg _)

/-- Recover a feasible relaxed competitor by range-bounded Lipschitz trials.
Both the weighted squared error and the energy excess are at most `ε`. -/
theorem Upper.bounded_trial (h : Upper D u C) (hf : Feasible P D p q u) (hε : 0 < ε) :
    ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧ (∀ x, v x ∈ Icc 0 P.s) ∧
      Integrable (fun x => D.w x * (v x - u x) ^ 2) ∧
      (∫ x, D.w x * (v x - u x) ^ 2) ≤ ε ∧ energy D.w v ≤ C + ε := by
  obtain ⟨J, f, hfJ, hi, herr, hE⟩ := h.2 ε hε
  have hs := (P.bL 0).1.trans (P.bL 0).2
  let φ : ℝ → ℝ := fun z => projIcc 0 P.s hs z
  have hφ : LipschitzWith 1 φ := (LipschitzWith.id.const_min P.s).const_max 0
  have hg : LipschitzWith J (φ ∘ f) := by simpa using hφ.comp hfJ
  have hle : (fun x => D.w x * ((φ ∘ f) x - u x) ^ 2) ≤ᵐ[volume]
      (fun x => D.w x * (f x - u x) ^ 2) := by
    filter_upwards [hf] with x hx
    rcases lt_or_ge ‖x‖ D.B with hx' | hx'
    · have hu : u x ∈ Icc 0 P.s :=
        ⟨(P.bL _).1.trans (hx hx').1, (hx hx').2.trans (P.bU _).2⟩
      have hfix : φ (u x) = u x := by unfold φ; rw [projIcc_of_mem _ hu]
      apply mul_le_mul_of_nonneg_left _ (D.nn x)
      apply sq_le_sq.mpr
      simpa only [Function.comp_apply, hfix, Real.dist_eq, NNReal.coe_one, one_mul] using
        hφ.dist_le_mul (f x) (u x)
    · simp [D.off x hx']
  have hj : Integrable (fun x => D.w x * ((φ ∘ f) x - u x) ^ 2) := by
    refine hi.mono' (D.int.1.mul ((hg.continuous.aestronglyMeasurable.sub h.1).pow 2)) ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (mul_nonneg (D.nn x) (sq_nonneg _))]
  exact ⟨J, φ ∘ f, hg, fun x => (projIcc 0 P.s hs (f x)).property, hj,
    (integral_mono_ae hj hi hle).trans herr, (energy_contract D.int D.nn hfJ hφ).trans hE⟩

private theorem violation_le {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) (z : ℝ) :
    max (a - z) 0 ^ 2 + max (z - b) 0 ^ 2 ≤ (z - y) ^ 2 := by
  rcases le_total z y with h | h
  · rw [max_eq_right (sub_nonpos.mpr (h.trans hb)), zero_pow (by decide : 2 ≠ 0),
      add_zero, sub_sq_comm z y]
    exact pow_le_pow_left₀ (le_max_right ..)
      (max_le (sub_le_sub_right ha z) (sub_nonneg.mpr h)) 2
  · rw [max_eq_right (sub_nonpos.mpr (ha.trans h)), zero_pow (by decide : 2 ≠ 0), zero_add]
    exact pow_le_pow_left₀ (le_max_right ..)
      (max_le (sub_le_sub_left hb z) (sub_nonneg.mpr h)) 2

/-- Only one hinge can contribute at a point where a feasible value exists. -/
theorem Feasible.penalty_le_error (hf : Feasible P D p q u) (hv : Continuous v)
    (hi : Integrable (fun x => D.w x * (v x - u x) ^ 2)) :
    penalty P D.w p q v ≤ ∫ x, D.w x * (v x - u x) ^ 2 := by
  have hL := loss_integrable D.int D.off P.hL.continuous hv p
  have hU := loss_integrable D.int D.off P.hU.continuous.neg hv.neg q
  simp only [Pi.neg_apply] at hU
  unfold penalty loss
  rw [← integral_add hL hU]
  apply integral_mono_ae (hL.add hU) hi
  filter_upwards [hf] with x hx
  rcases lt_or_ge ‖x‖ D.B with ha | ha
  · dsimp only [Pi.add_apply]
    rw [neg_sub_neg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (violation_le (hx ha).1 (hx ha).2 (v x)) (D.nn x)
  · simp [D.off x ha]

/-- For every penalty coefficient a feasible relaxed competitor can be tested
by a bounded Lipschitz function at arbitrarily small excess cost. -/
theorem Upper.cost_trial (h : Upper D u C) (hf : Feasible P D p q u)
    (hl : 0 < l) (hε : 0 < ε) :
    ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧ (∀ x, v x ∈ Icc 0 P.s) ∧
      cost P D.w l p q v ≤ C + ε := by
  let δ := ε / (1 + l)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨J, v, hv, hb, hi, herr, hE⟩ := h.bounded_trial hf hd
  have hp := (hf.penalty_le_error hv.continuous hi).trans herr
  refine ⟨J, v, hv, hb, (add_le_add hE (mul_le_mul_of_nonneg_left hp hl.le)).trans_eq ?_⟩
  rw [add_assoc, ← one_add_mul, mul_div_cancel₀ _ (by positivity : 1 + l ≠ 0)]

end Weighted
