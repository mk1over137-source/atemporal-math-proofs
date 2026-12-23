-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCancellation
public import WeightedLimit
public import WeightedSymLimit
public import WeightedDrift

@[expose] public section

/-! # The first limit of the stationary Gaussian equation -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] {S : Shells ι} {P : Profiles} {p q : Space n}
  {u φ : Space n → ℝ} {a : ℕ → ℝ} {f : ℕ → Space n → ℝ} {l b : ℝ}

/-- Stationarity controls the smoothed functions at the drifted points. The
uniform slope bound controls the remaining displacement, of order h. -/
private theorem average_limit (hf : ∀ j, P.Good (f j))
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ j, 0 < a j)
    (he : ∀ j x, (f j x - heatAverage (a j) (f j) (drift S.force (a j) x)) / a j =
      l * reaction P p q (f j) x) (x : Space n) :
    Tendsto (fun j => heatAverage (a j) (f j) x) atTop (𝓝 (u x)) := by
  have h₁ : Tendsto (fun j => heatAverage (a j) (f j) (drift S.force (a j) x))
      atTop (𝓝 (u x)) := by
    have hh := (reaction_tendsto (u := u) P p q (ht x)).const_mul l
    refine Tendsto.congr' ?_ (show Tendsto (fun j => f j x -
        l * reaction P p q (f j) x * a j) atTop (𝓝 (u x)) by
      simpa only [mul_zero, sub_zero] using (ht x).sub (hh.mul ha))
    filter_upwards with j
    rw [← he, div_mul_cancel₀ _ (hp j).ne', sub_sub_cancel]
  have h₂ : Tendsto (fun j => (P.K : ℝ) * (a j * ‖S.force x‖)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (ha.mul_const ‖S.force x‖).const_mul (P.K : ℝ)
  rw [tendsto_iff_dist_tendsto_zero] at h₁ ⊢
  have h₃ := h₂.add h₁
  rw [add_zero] at h₃
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h₃
  intro j
  refine (dist_triangle _ (heatAverage (a j) (f j) (drift S.force (a j) x)) _).trans
    (add_le_add_left ?_ _)
  have h := (heatAverage_lipschitz (hp j) (hf j).1).dist_le_mul x (drift S.force (a j) x)
  simpa only [dist_eq_norm, drift, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (hp j).le] using h

private theorem reaction_limit (hf : ∀ j, P.Good (f j))
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (p q : Space n) (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, φ x * reaction P p q (f j) x) atTop
      (𝓝 (∫ x, φ x * reaction P p q u x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * P.s)
    (fun j => (hd.mul (reaction_cont P p q (hf j).1.continuous)).aestronglyMeasurable)
    ((hd.integrable_of_hasCompactSupport hc).norm.mul_const P.s) ?_ ?_
  · intro j
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (reaction_bound (hf j) _ _ _) (norm_nonneg _)
  · exact .of_forall fun x => (reaction_tendsto P p q (ht x)).const_mul _

private theorem stationarity_split {h : ℝ} (hh : 0 < h) (hu : P.Good u)
    (he : ∀ x, (u x - heatAverage h u (drift S.force h x)) / h =
      l * reaction P p q u x) (hd : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * ((u x - heatAverage h u x) / h)) +
      (∫ x, φ x * ((heatAverage h u x - heatAverage h u (drift S.force h x)) / h)) =
      l * ∫ x, φ x * reaction P p q u x := by
  have hv := (heatAverage_lipschitz hh hu.1).continuous
  have ht : Continuous (drift S.force h : Space n → Space n) :=
    continuous_id.sub ((continuous_const (y := h)).smul S.cont_force)
  have hi {g : Space n → ℝ} (hg : Continuous g) : Integrable (fun x => φ x * g x) :=
    (hd.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have h₁ : Integrable (fun x => φ x * ((u x - heatAverage h u x) / h)) :=
    hi ((hu.1.continuous.sub hv).div_const h)
  have h₂ : Integrable (fun x => φ x *
      ((heatAverage h u x - heatAverage h u (drift S.force h x)) / h)) :=
    hi ((hv.sub (hv.comp ht)).div_const h)
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← mul_add, ← add_div, sub_add_sub_cancel, he, mul_left_comm]

/-- Any pointwise limit of stationary functions with the common slope bound
solves the weak equation. In particular, no convergence of Hessians is required. -/
theorem Shells.drift_equation (S : Shells ι) (hf : ∀ j, P.Good (f j)) (hu : P.Good u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hp : ∀ j, 0 < a j)
    (he : ∀ j x, (f j x - heatAverage (a j) (f j) (drift S.force (a j) x)) / a j =
      l * reaction P p q (f j) x) : DriftEquation S.force P l p q u := by
  intro φ hd hc
  obtain ⟨J, hJ⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h₁ := symmetric_limit (fun j => (hf j).1) hu.1 ht ha hJ hc
  have hv := average_limit hf ht (tendsto_nhds_of_tendsto_nhdsWithin ha) hp he
  have h₂ := drift_limit (fun j => heatAverage_lipschitz (hp j) (hf j).1)
    hu.1 hv ha S.cont_force hd.continuous hc
  have h₃ := reaction_limit hf ht p q hd.continuous hc
  exact tendsto_nhds_unique_of_eventuallyEq (h₁.add h₂) (h₃.const_mul l)
    (.of_forall fun j => stationarity_split (hp j) (hf j) (he j) hd.continuous hc)

/-- First remove the Gaussian time step with every confining shell fixed. -/
theorem Shells.confined_equation (S : Shells ι) (P : Profiles) (p q : Space n)
    (hl : 0 ≤ l) (hb : ∀ i, b ≤ S.R i) :
    ∃ u, P.Good u ∧ Aligned b p q u ∧ DriftEquation S.force P l p q u ∧
      WeightedEquation S.weight P l p q u := by
  obtain ⟨a, ha, h⟩ := admissible_steps S
  choose f hf ho he using fun j => S.discrete hb P p q hl (h j).1 (h j).2.2
  obtain ⟨u, hu, σ, hσ, ht⟩ := good_subseq hf
  have hd := S.drift_equation (f := f ∘ σ) (fun j => hf (σ j)) hu ht
    (ha.comp hσ.tendsto_atTop) (fun j => (h (σ j)).1) (p := p) (q := q)
    (l := l) (fun j => he (σ j))
  exact ⟨u, hu, aligned_limit (f := f ∘ σ) (fun j => ho (σ j)) ht, hd, S.toWeighted hu.1 hd⟩

end Weighted
