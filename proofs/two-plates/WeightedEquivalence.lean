-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedScale
public import WeightedApprox
public import WeightedIBP
public import WeightedExterior

@[expose] public section

/-! # Distributional derivatives and the Lipschitz graph on a ball -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff

variable {D : Domain n} {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}

/-- One radius threshold for a field extended by zero, with the error on the ball. -/
private theorem field_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Space n → E} {B ε : ℝ} (hB : 0 < B)
    (h : MemLp f 2 (volume.restrict (ball 0 B))) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1 - δ < c → c ≤ 1 → ∀ φ : ContDiffBump (0 : Space n),
      φ.rOut ≤ δ → (∫ x in ball 0 B,
        ‖smooth (φ.normed volume) ((ball 0 B).indicator f) (c • x) - f x‖ ^ 2) ≤ ε := by
  have hf : MemLp ((ball 0 B).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr h
  obtain ⟨δ, hδ, ha⟩ := inward_approx (n := n) (E := E) hB hf
    (integrable_ball_extension h) hε
  refine ⟨δ, hδ, fun c hc hc1 φ hr => ?_⟩
  have ho : ∀ y, δ ≤ ‖y‖ → φ.normed volume y = 0 := by
    intro y hy
    by_contra hne
    have hm : y ∈ Function.support (φ.normed volume) := hne
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hm
    exact hm.not_ge (hr.trans hy)
  refine le_trans (le_of_eq ?_) (ha c hc hc1 _ φ.continuous_normed φ.nonneg_normed
    ho φ.integral_normed)
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [indicator_of_mem hx]

/-- Inward sampling allows a full-ball L² estimate without extending the derivative
identity across the boundary. The Lipschitz constant may depend on the error. -/
theorem WeakH1.recovery (h : WeakH1 D u G) (hB : 0 < D.B) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Space n → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∫ x in ball 0 D.B, (v x - u x) ^ 2) ≤ ε ∧
      (∫ x in ball 0 D.B, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := field_approx hB h.2.1 hε
  obtain ⟨η, hη, hg⟩ := field_approx hB h.2.2.1 (show 0 < ε / 4 by positivity)
  obtain ⟨c, r, hc, h1, hcu, hcg, hr, hru, hrg, hgap, ht⟩ :=
    inward_parameters (A := ∫ x in ball 0 D.B, ‖G x‖ ^ 2) hB hδ hη hε
  let φ : ContDiffBump (0 : Space n) := ⟨r / 2, r, by positivity, by linarith⟩
  have ho : ∀ y, r ≤ ‖y‖ → φ.normed volume y = 0 := by
    intro y hy
    by_contra hne
    have hm : y ∈ Function.support (φ.normed volume) := hne
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hm
    exact hm.not_ge hy
  obtain ⟨⟨hdiff, hs⟩, hd⟩ := h.inward φ.contDiff_normed φ.hasCompactSupport_normed ho hc hgap
  refine ⟨_, hdiff, hs, ?_, inward_bound h.2.2.1 φ.contDiff_normed φ.hasCompactSupport_normed
    hc h1 hd ht (hg c hcg h1 φ hrg)⟩
  simpa only [Real.norm_eq_abs, sq_abs] using hu c hcu h1 φ hru

/-- Ambient smooth compact approximants are globally Lipschitz. -/
theorem WeakH1.graph (h : WeakH1 D u G) (hB : 0 < D.B) : H1 D u G := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro ε hε
  obtain ⟨v, hd, hc, he⟩ := h.recovery hB hε
  obtain ⟨J, hJ⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact ⟨J, v, hJ, he⟩

/-- Both definitions use the same Lebesgue representative and the same derivative field. -/
theorem h1_iff_weak (hB : 0 < D.B) : H1 D u G ↔ WeakH1 D u G :=
  ⟨H1.weak, fun h => h.graph hB⟩

/-- Intrinsic form with no measurability assumption outside the open ball.
The two L² hypotheses are common to both descriptions. -/
theorem h1_ball_iff {B : ℝ} (hB : 0 < B) (hu : MemLp u 2 (volume.restrict (ball 0 B)))
    (hg : MemLp G 2 (volume.restrict (ball 0 B))) :
    (∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
      (∫ x in ball 0 B, (v x - u x) ^ 2) ≤ ε ∧
      (∫ x in ball 0 B, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε) ↔
    (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 B →
      ∀ v : Space n, (∫ x in ball 0 B, φ x * G x v) =
        -(∫ x in ball 0 B, fderiv ℝ φ x v * u x)) := by
  let S : Shells Empty := ⟨fun _ => 0, fun _ => 1, by simp, by simp⟩
  let U := (ball 0 B).indicator u
  have hm : AEStronglyMeasurable U volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hu.aestronglyMeasurable
  have he : U =ᵐ[volume.restrict (ball 0 B)] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact indicator_of_mem hx _
  have ha := (memLp_congr_ae he).mpr hu
  have hv (v : Space n → ℝ) :
      (∫ x in ball 0 B, (v x - U x) ^ 2) = ∫ x in ball 0 B, (v x - u x) ^ 2 :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have ht (φ : Space n → ℝ) (v : Space n) :
      (∫ x in ball 0 B, fderiv ℝ φ x v * U x) = ∫ x in ball 0 B, fderiv ℝ φ x v * u x :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hb : (S.domain B n).B = B := rfl
  simpa only [H1, WeakH1, BallWeak, hb, hm, ha, hg, true_and, hv, ht] using
    (h1_iff_weak (D := S.domain B n) (u := U) (G := G) hB)

end Weighted
