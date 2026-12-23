-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCapacityApprox

@[expose] public section

/-! # Prescribed values in the graph limit -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped NNReal Topology ENNReal

variable {n : ℕ} {D : Domain n} {p q : Space n} {α β ε C : ℝ}
  {u v : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}


namespace Condenser

private theorem plateError_midpoint {c : ℝ} (hu : Continuous u) (hv : Continuous v)
    (he : plateError D p α c u ≤ ε) (he' : plateError D p α c v ≤ ε) :
    plateError D p α c (fun x => (u x + v x) / 2) ≤ ε := by
  have hi {f : Space n → ℝ} (hf : Continuous f) :
      IntegrableOn (fun x => D.w x * (f x - c) ^ 2) (closedBall p α) :=
    (weight_mul_continuous D.int D.off (f := fun x => (f x - c) ^ 2) (by fun_prop)).integrableOn
  have hm : Continuous (fun x => (u x + v x) / 2) := by fun_prop
  refine le_trans ?_ (show (plateError D p α c u + plateError D p α c v) / 2 ≤ ε by linarith)
  unfold plateError
  rw [← integral_add (hi hu) (hi hv), ← integral_div]
  apply integral_mono (hi hm) (((hi hu).add (hi hv)).div_const 2)
  intro x
  simp only [Pi.add_apply]
  nlinarith only [mul_nonneg (D.nn x) (sq_nonneg (u x - v x))]

theorem Near.mid (hu : Near D p q α β C ε u) (hv : Near D p q α β C ε v) :
    Near D p q α β C ε (fun x => (u x + v x) / 2) := by
  obtain ⟨J, hJ⟩ := hu.lip
  obtain ⟨K, hK⟩ := hv.lip
  have he : 0 ≤ energy D.w (u - v) :=
    integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, plateError_midpoint hJ.continuous hK.continuous hu.high hv.high,
    plateError_midpoint hJ.continuous hK.continuous hu.low hv.low⟩
  · refine ⟨J + K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := (hJ.add hK).dist_le_mul x y
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.dist_eq] at h
    exact (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans h
  · intro x
    exact ⟨div_nonneg (add_nonneg (hu.range x).1 (hv.range x).1) two_pos.le,
      by linarith only [(hu.range x).2, (hv.range x).2]⟩
  · linarith only [energy_midpoint D.int hJ hK, he, hu.bound, hv.bound]

variable {c : ℝ}

/-- The global density vanishes off the ball, so the interior graph suffices. -/
private theorem value_integrable (h : H1 D v G) (hw : ∀ x, D.w x ≤ 1) (c : ℝ) :
    Integrable (fun x => D.w x * (v x - c) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) D.B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact (weighted_bound hw (h.2.1.sub (memLp_const c)).integrable_sq (fun _ => sq_nonneg _)).1

private theorem limit_error_le (h : H1 D v G) (hw : ∀ x, D.w x ≤ 1)
    {J : ℝ≥0} (hu : LipschitzWith J u)
    (hd : (∫ x in ball 0 D.B, (u x - v x) ^ 2) ≤ ε) (he : plateError D p α c u ≤ ε) :
    plateError D p α c v ≤ 4 * ε := by
  have hu' := h1_lipschitz D hu
  obtain ⟨hi, hj⟩ := weighted_bound hw (hu'.2.1.sub h.2.1).integrable_sq (fun _ => sq_nonneg _)
  have hk := (setIntegral_le_integral (s := closedBall p α) hi
    (.of_forall fun x => mul_nonneg (D.nn x) (sq_nonneg _))).trans (hj.trans hd)
  have hh := value_integrable hu' hw c
  have hl : plateError D p α c v ≤ 2 * (plateError D p α c u +
      ∫ x in closedBall p α, D.w x * (u x - v x) ^ 2) := by
    unfold plateError
    have hi' : Integrable (fun x => D.w x * (u x - v x) ^ 2) := hi
    rw [← integral_add hh.integrableOn hi'.integrableOn, ← integral_const_mul]
    apply integral_mono (value_integrable h hw c).integrableOn
      ((hh.integrableOn.add hi'.integrableOn).const_mul 2)
    intro x
    simp only [Pi.add_apply]
    nlinarith only [mul_nonneg (D.nn x) (sq_nonneg (2 * u x - v x - c))]
  simp only [Pi.sub_apply] at hk
  linarith only [he, hk, hl]

theorem trace_limit (h : H1 D v G) (hw : ∀ x, D.w x ≤ 1)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (u : Space n → ℝ), LipschitzWith J u ∧
      (∫ x in ball 0 D.B, (u x - v x) ^ 2) ≤ ε ∧ plateError D p α c u ≤ ε) :
    Trace D p α c v := by
  have hz : plateError D p α c v = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (plateError_nn ..)
    obtain ⟨J, u, hu, hd, he⟩ := ha (ε / 4) (by positivity)
    linarith only [limit_error_le h hw hu hd he]
  have hi : ∀ᵐ x ∂volume.restrict (closedBall p α), D.w x * (v x - c) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (D.nn x) (sq_nonneg _))
      (value_integrable h hw c).integrableOn).mp hz
  rw [ae_restrict_iff' measurableSet_closedBall] at hi
  filter_upwards [hi] with x hx
  intro hx' hd
  have hzero := hx (mem_closedBall.mpr (by rwa [dist_eq_norm]))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (D.pos x hx').ne'))

end Condenser

end Weighted
