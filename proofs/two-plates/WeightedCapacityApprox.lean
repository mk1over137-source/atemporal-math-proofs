-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCapacityCollar

@[expose] public section

/-! # Bounds on approximate condenser trials -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped NNReal Topology ENNReal

variable {n : ℕ} {D : Domain n} {p q : Space n} {α β ε C : ℝ}
  {u v : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}


namespace Condenser

/-- The value c is prescribed almost everywhere on the part of a plate inside the ball. -/
def Trace (D : Domain n) (p : Space n) (α c : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ᵐ x, ‖x‖ < D.B → ‖x - p‖ ≤ α → u x = c

private theorem clip_error {c : ℝ} {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hc : φ c = c)
    (h : Trace D p α c u) (hv : Continuous v)
    (hi : Integrable (fun x => D.w x * (v x - u x) ^ 2)) :
    plateError D p α c (φ ∘ v) ≤ ∫ x, D.w x * (v x - u x) ^ 2 := by
  have hj := weight_mul_continuous D.int D.off ((hφ.continuous.comp hv).sub
    (continuous_const (y := c)) |>.pow 2)
  refine le_trans (integral_mono_ae (hj.integrableOn (s := closedBall p α)) hi.integrableOn ?_)
    (setIntegral_le_integral hi (.of_forall fun x => mul_nonneg (D.nn x) (sq_nonneg _)))
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_closedBall] with x hx hx'
  change D.w x * (φ (v x) - c) ^ 2 ≤ D.w x * (v x - u x) ^ 2
  rcases lt_or_ge ‖x‖ D.B with ht | ht
  · rw [mem_closedBall, dist_eq_norm] at hx'
    rw [hx ht hx']
    apply mul_le_mul_of_nonneg_left _ (D.nn x)
    apply sq_le_sq.mpr
    simpa only [Real.dist_eq, hc, NNReal.coe_one, one_mul] using hφ.dist_le_mul (v x) c
  · simp [D.off x ht]

private theorem trial (hu : Upper D u C) (hp : Trace D p α 1 u)
    (hq : Trace D q β 0 u) (hε : 0 < ε) :
    ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧ (∀ x, v x ∈ Icc (0 : ℝ) 1) ∧
      energy D.w v ≤ C + ε ∧ plateError D p α 1 v + plateError D q β 0 v ≤ 2 * ε := by
  let φ : ℝ → ℝ := fun z => max 0 (min 1 z)
  have hφ : LipschitzWith 1 φ := (LipschitzWith.id.const_min 1).const_max 0
  obtain ⟨J, v, hv, hi, hdist, hE⟩ := hu.2 ε hε
  refine ⟨J, φ ∘ v, by simpa using hφ.comp hv,
    fun x => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩,
    (energy_contract D.int D.nn hv hφ).trans hE, ?_⟩
  rw [two_mul]
  exact add_le_add ((clip_error hφ (by simp [φ]) hp hv.continuous hi).trans hdist)
    ((clip_error hφ (by simp [φ]) hq hv.continuous hi).trans hdist)

/-- At fixed penalty strength, shrinking the two collars controls the penalized
minimum by the energy of any Sobolev competitor with the prescribed values. -/
private theorem cost_bound (hu : Upper D u C) (hp : Trace D p α 1 u)
    (hq : Trace D q β 0 u) (hε : 0 < ε) {l : ℝ} (hl : 0 < l) :
    ∃ (k : ℕ) (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
      (∀ x, v x ∈ Icc (0 : ℝ) 1) ∧ cost (collars α β k) D.w l p q v ≤ C + ε := by
  let δ := ε / (1 + 3 * l)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨J, v, hv, hr, he, hh⟩ := trial hu hp hq hδ
  have hj := (penalty_limit D p q α β hv.continuous hr).eventually
    (gt_mem_nhds (show plateError D p α 1 v + plateError D q β 0 v < 3 * δ by linarith))
  obtain ⟨k, hk⟩ := hj.exists
  refine ⟨k, J, v, hv, hr, (add_le_add he (mul_le_mul_of_nonneg_left hk.le hl.le)).trans_eq ?_⟩
  have hc : δ * (1 + 3 * l) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hc]

/-- Tightening energy and trace bounds for clipped Lipschitz functions. -/
structure Near (D : Domain n) (p q : Space n) (α β C ε : ℝ) (u : Space n → ℝ) : Prop where
  lip : ∃ J : ℝ≥0, LipschitzWith J u
  range : ∀ x, u x ∈ Icc (0 : ℝ) 1
  bound : energy D.w u ≤ C + min ε 1
  high : plateError D p α 1 u ≤ ε
  low : plateError D q β 0 u ≤ ε

/-- Comparison of the penalized problems yields clipped functions at the target
centers with arbitrarily small error on both plates. -/
theorem transfer {b r t : ℝ} {e : Space n} (hsel : ∀ P, Selected P D b)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b)
    (hu : Upper D u C) (hC : 0 ≤ C) (ha : Trace D p α 1 u) (hb : Trace D q β 0 u)
    (hε : 0 < ε) : ∃ v, Near D (r • e) ((-t) • e) α β C ε v := by
  let l := (C + 1) / ε
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨k, J, v, hv, hv', hk⟩ := cost_bound hu ha hb (lt_min hε zero_lt_one) hl
  obtain ⟨z, hz, _, hmin⟩ := (hsel (collars α β k)).soft_compare hl he hp hq hr ht
  have hcost := (hmin J v hv hv').trans hk
  have hlower := penalty_lower D (r • e) ((-t) • e) α β k hz.1.continuous hz.2
  have hhi := plateError_nn D (r • e) α 1 z
  have hlo := plateError_nn D ((-t) • e) β 0 z
  have hE : 0 ≤ energy D.w z := integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  have h₁ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlower hl.le)).trans hcost
  have h₂ : plateError D (r • e) α 1 z + plateError D ((-t) • e) β 0 z ≤ ε := by
    apply le_of_mul_le_mul_left _ hl
    rw [show l * ε = C + 1 from div_mul_cancel₀ _ hε.ne']
    exact (le_add_of_nonneg_left hE).trans (h₁.trans (add_le_add le_rfl (min_le_right ..)))
  exact ⟨z, ⟨_, hz.1⟩, hz.2,
    (le_add_of_nonneg_right (mul_nonneg hl.le (add_nonneg hhi hlo))).trans h₁,
    (le_add_of_nonneg_right hlo).trans h₂, (le_add_of_nonneg_left hhi).trans h₂⟩

end Condenser

end Weighted
