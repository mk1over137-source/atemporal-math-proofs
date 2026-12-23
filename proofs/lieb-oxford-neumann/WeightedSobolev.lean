-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRelax

@[expose] public section

/-! # Strong graph closure on the open ball

Use Lebesgue measure for the simultaneous approximation of values and derivatives.
The weighted energy enters only in the comparison with `Upper`. The derivative
integrability argument adapts Mohan Kolli's Neumann companion `WeakMinBase`.
-/

noncomputable section
namespace Weighted

open Metric MeasureTheory Filter Set
open scoped NNReal

variable {n : ℕ} {J : ℝ≥0} {D : Domain n} {u v : Space n → ℝ}
  {G : Space n → Space n →L[ℝ] ℝ}

/-- Membership of the pair `(u, G)` in the strong L² graph closure of Lipschitz
restrictions. Both errors are squared L² distances on the open ball. The ambient
representative of `u` is measurable up to null sets, as required by `Upper`.
No trace is prescribed, and the approximants need no common Lipschitz bound. -/
def H1 (D : Domain n) (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧
  MemLp u 2 (volume.restrict (ball 0 D.B)) ∧
  MemLp G 2 (volume.restrict (ball 0 D.B)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
    (∫ x in ball 0 D.B, (v x - u x) ^ 2) ≤ ε ∧
    (∫ x in ball 0 D.B, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε

private theorem graph_memLp (B : ℝ) (hu : LipschitzWith J u) :
    MemLp u 2 (volume.restrict (ball 0 B)) ∧
    MemLp (fderiv ℝ u) 2 (volume.restrict (ball 0 B)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  constructor
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) B).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    apply MemLp.of_bound hu.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  · exact MemLp.of_bound (measurable_fderiv ℝ u).aestronglyMeasurable (J : ℝ)
      (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hu)

/-- Every global Lipschitz function supplies its own approximating pair. -/
theorem h1_lipschitz (D : Domain n) (hu : LipschitzWith J u) :
    H1 D u (fderiv ℝ u) := by
  obtain ⟨hv, hg⟩ := graph_memLp D.B hu
  refine ⟨hu.continuous.aestronglyMeasurable, hv, hg, ?_⟩
  intro ε hε
  exact ⟨J, u, hu, by simp [hε.le], by simp [hε.le]⟩

theorem weighted_bound (hw : ∀ x, D.w x ≤ 1) {g : Space n → ℝ}
    (hi : IntegrableOn g (ball 0 D.B)) (hg : ∀ x, 0 ≤ g x) :
    Integrable (fun x => D.w x * g x) ∧
      (∫ x, D.w x * g x) ≤ ∫ x in ball 0 D.B, g x := by
  let F := fun x => D.w x * g x
  have hf : IntegrableOn F (ball 0 D.B) := by
    apply hi.bdd_mul D.int.1.restrict (c := 1)
    filter_upwards with x
    rw [Real.norm_of_nonneg (D.nn x)]
    exact hw x
  have he : (ball 0 D.B).indicator F = F := by
    funext x
    by_cases hx : x ∈ ball (0 : Space n) D.B
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp [F, D.off x (le_of_not_gt (mt mem_ball_zero_iff.mpr hx))]
  change Integrable F ∧ (∫ x, F x) ≤ _
  rw [← he, integrable_indicator_iff measurableSet_ball, integral_indicator measurableSet_ball]
  exact ⟨hf, integral_mono hf hi (fun x => mul_le_of_le_one_left (hg x) (hw x))⟩

theorem derivative_square {E : Type*} [SeminormedAddGroup E] {δ : ℝ}
    (hδ : 0 < δ) (A B : E) :
    ‖A‖ ^ 2 ≤ (1 + δ) * ‖B‖ ^ 2 + (1 + δ⁻¹) * ‖A - B‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add A B) 2).trans ?_
  field_simp
  linarith only [sq_nonneg (δ * ‖B‖ - ‖A - B‖)]

private theorem energy_approx (hw : ∀ x, D.w x ≤ 1)
    (hG : MemLp G 2 (volume.restrict (ball 0 D.B)))
    (hv : MemLp (fderiv ℝ v) 2 (volume.restrict (ball 0 D.B))) {δ : ℝ} (hδ : 0 < δ) :
    energy D.w v ≤ (1 + δ) * (∫ x, D.w x * ‖G x‖ ^ 2) +
      (1 + δ⁻¹) * ∫ x in ball 0 D.B, ‖fderiv ℝ v x - G x‖ ^ 2 := by
  have hm := (weighted_bound hw hv.norm.integrable_sq (fun _ => sq_nonneg _)).1
  have hi := (weighted_bound hw hG.norm.integrable_sq (fun _ => sq_nonneg _)).1
  obtain ⟨hj, hle⟩ := weighted_bound hw (hv.sub hG).norm.integrable_sq
    (fun _ => sq_nonneg _)
  have ha := hi.const_mul (1 + δ)
  have hb := hj.const_mul (1 + δ⁻¹)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb]
  refine integral_mono hm (ha.add hb) ?_
  intro x
  simp only [Pi.sub_apply]
  apply (mul_le_mul_of_nonneg_left (derivative_square hδ (fderiv ℝ v x) (G x)) (D.nn x)).trans_eq
  ring

/-- The graph closure embeds in the epigraph of the weighted relaxation. -/
theorem H1.upper (h : H1 D u G) (hw : ∀ x, D.w x ≤ 1) :
    Upper D u (∫ x, D.w x * ‖G x‖ ^ 2) := by
  obtain ⟨hu, hv, hg, happ⟩ := h
  refine ⟨hu, ?_⟩
  intro ε hε
  let C := ∫ x, D.w x * ‖G x‖ ^ 2
  have hc : 0 ≤ C := integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  let δ := (ε / 2) / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : δ * C ≤ ε / 2 := by
    calc
      δ * C ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨J, v, hl, hx, hy⟩ := happ (min ε ((ε / 2) / (1 + δ⁻¹))) (by positivity)
  obtain ⟨hm, hd⟩ := graph_memLp D.B hl
  obtain ⟨hi, hz⟩ := weighted_bound hw (hm.sub hv).integrable_sq (fun _ => sq_nonneg _)
  refine ⟨J, v, hl, hi, hz.trans (le_min_iff.mp hx).1, (energy_approx hw hg hd hδ).trans ?_⟩
  have hb := (le_div_iff₀' (by positivity)).mp (le_min_iff.mp hy).2
  change (1 + δ) * C + _ ≤ C + ε
  linarith only [ha, hb]

end Weighted
