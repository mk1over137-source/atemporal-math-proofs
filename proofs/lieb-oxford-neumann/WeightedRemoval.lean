-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDrift
public import WeightedTests
public import WeightedValue

@[expose] public section

/-! # Removing exterior confinement in the weak equation

The weight error vanishes by domination even though the derivatives need
not converge pointwise. At fixed weight, each coordinate derivative is
tested against an L¹ function. The reaction terms converge directly.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

section

variable {K : ℝ≥0} {D : Domain n} {W f : ℕ → Space n → ℝ}
  {u φ : Space n → ℝ} {P : Profiles}

/-- Expand the test differential and apply weak convergence in each direction. -/
private theorem fixed_gradient_limit (hw : ∀ x, D.w x ≤ 1)
    (hf : ∀ j, LipschitzWith K (f j)) (hu : LipschitzWith K u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, D.w x * fderiv ℝ (f j) x (gradient φ x)) atTop
      (𝓝 (∫ x, D.w x * fderiv ℝ u x (gradient φ x))) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨J, hJ⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hg := (h1_lipschitz D hJ).2.2.1
  have he {g : Space n → ℝ} (h : LipschitzWith K g) :
      (∫ x, D.w x * fderiv ℝ g x (gradient φ x)) =
        ∑ i, ∫ x, D.w x * fderiv ℝ φ x (b i) * fderiv ℝ g x (b i) := by
    refine (integral_pairGrad hw (h1_lipschitz D h).2.2.1 hg).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [b, mul_right_comm (D.w _) (fderiv ℝ g _ _)]
    · intro x hx
      rw [D.off x (le_of_not_gt (mt mem_ball_zero_iff.mpr hx)), zero_mul, zero_mul]
  simp_rw [he hu, fun j => he (hf j)]
  apply tendsto_finsetSum
  intro i _
  exact direction_limit hf hu ht (weight_mul_continuous D.int D.off
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)) (b i)

/-- A pointwise bound by one integrable function controls replacement of the weight. -/
private theorem replace_weight {G : ℕ → Space n → ℝ} {H : Space n → ℝ} {A : ℝ}
    (hm : ∀ j, Measurable (W j)) (hb : ∀ j x, D.w x ≤ W j x ∧ W j x ≤ 1)
    (hw : ∀ᵐ x, Tendsto (fun j => W j x) atTop (𝓝 (D.w x)))
    (hg : ∀ j, Measurable (G j)) (hi : Integrable H) (hG : ∀ j x, ‖G j x‖ ≤ H x)
    (hl : Tendsto (fun j => ∫ x, D.w x * G j x) atTop (𝓝 A)) :
    Tendsto (fun j => ∫ x, W j x * G j x) atTop (𝓝 A) := by
  have hlim : Tendsto (fun j => ∫ x, (W j x - D.w x) * G j x) atTop (𝓝 0) := by
    rw [← integral_zero (α := Space n) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence H (fun j =>
      (((hm j).aestronglyMeasurable.sub D.int.1).mul (hg j).aestronglyMeasurable)) hi ?_ ?_
    · intro j
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hb j x).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((sub_le_self _ (D.nn x)).trans (hb j x).2)).trans (hG j x)
    · filter_upwards [hw] with x hx
      have ht := hx.sub_const (D.w x)
      rw [sub_self] at ht
      refine ht.zero_mul_isBoundedUnder_le ⟨H x, ?_⟩
      rw [eventually_map]
      exact .of_forall fun j => hG j x
  have ht := hlim.add hl
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with j
  have hj := hi.mono' (hg j).aestronglyMeasurable (.of_forall (hG j))
  have h₁ := hj.bdd_mul (hm j).aestronglyMeasurable (c := 1) (.of_forall fun x => by
    rw [Real.norm_of_nonneg ((D.nn x).trans (hb j x).1)]
    exact (hb j x).2)
  have h₂ := hj.bdd_mul D.int.1 (c := 1) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (D.nn x)]
    exact (hb j x).1.trans (hb j x).2)
  simp only [sub_mul, integral_sub h₁ h₂, sub_add_cancel]

/-- The common Lipschitz constant supplies an integrable bound against a compact test. -/
private theorem moving_gradient_limit (hm : ∀ j, Measurable (W j))
    (hb : ∀ j x, D.w x ≤ W j x ∧ W j x ≤ 1)
    (hw : ∀ᵐ x, Tendsto (fun j => W j x) atTop (𝓝 (D.w x)))
    (hf : ∀ j, LipschitzWith K (f j)) (hu : LipschitzWith K u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, W j x * fderiv ℝ (f j) x (gradient φ x)) atTop
      (𝓝 (∫ x, D.w x * fderiv ℝ u x (gradient φ x))) := by
  have hi := (hd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := volume) (hc.fderiv ℝ)
  have hw' (x : Space n) := (hb 0 x).1.trans (hb 0 x).2
  refine replace_weight hm hb hw ?_ (hi.norm.const_mul (K : ℝ)) ?_
    (fixed_gradient_limit hw' hf hu ht hd hc)
  · intro j
    have hφ : Measurable (gradient φ) :=
      (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space n) (F := ℝ)).continuous.measurable.comp
      ((measurable_fderiv ℝ (f j)).prodMk hφ)
  · intro j x
    have h := (fderiv ℝ (f j) x).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ (hf j)) (gradient φ x)
    rwa [gradient, LinearIsometryEquiv.norm_map] at h

/-- The bounded reactions converge against the moving weights by domination. -/
private theorem moving_reaction_limit {w : Space n → ℝ} (hm : ∀ j, Measurable (W j))
    (hb : ∀ j x, ‖W j x‖ ≤ 1) (hw : ∀ᵐ x, Tendsto (fun j => W j x) atTop (𝓝 (w x)))
    (hf : ∀ j, P.Good (f j)) (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hi : Integrable φ) (p q : Space n) :
    Tendsto (fun j => ∫ x, W j x * φ x * reaction P p q (f j) x) atTop
      (𝓝 (∫ x, w x * φ x * reaction P p q u x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    ((hm j).aestronglyMeasurable.mul hi.1).mul
      (reaction_cont P p q (hf j).1.continuous).aestronglyMeasurable)
    (hi.norm.mul_const P.s) ?_ ?_
  · intro j
    filter_upwards with x
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hb j x))
      (reaction_bound (hf j) p q x) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [hw] with x hx
    exact (hx.mul_const (φ x)).mul (reaction_tendsto P p q (ht x))

end

/-- Along any strictly increasing sequence of exterior penalties, the ambient
weak equations pass to the density cut off on the open ball. -/
theorem Shells.remove_exterior {ι : Type} [Fintype ι] (S : Shells ι) {P : Profiles}
    {p q : Space n} {f : ℕ → Space n → ℝ} {u : Space n → ℝ}
    {B l : ℝ} {σ : ℕ → ℕ} (hB : 0 < B) (hσ : StrictMono σ)
    (hf : ∀ j, P.Good (f j)) (hu : P.Good u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (he : ∀ j, WeightedEquation
      (S.exterior B ((σ j : ℝ) + 1) hB (by positivity)).weight P l p q (f j)) :
    WeightedEquation (S.domain B n).w P l p q u := by
  let T := fun j => S.exterior B ((σ j : ℝ) + 1) hB (by positivity)
  let W := fun j => (T j).weight (n := n)
  have hm (j : ℕ) : Measurable (W j) := (T j).cont_weight.measurable
  have hb (j : ℕ) (x : Space n) : (S.domain B n).w x ≤ W j x ∧ W j x ≤ 1 := by
    refine ⟨S.weight_le hB (m := (σ j : ℝ) + 1) (by positivity) x, ?_⟩
    have h := (T j).le_one (‖x‖ + 1) x
    change (ball 0 (‖x‖ + 1)).indicator (T j).weight x ≤ 1 at h
    rwa [indicator_of_mem (mem_ball_zero_iff.mpr (lt_add_one _))] at h
  have hw : ∀ᵐ x : Space n, Tendsto (fun j => W j x) atTop (𝓝 ((S.domain B n).w x)) := by
    filter_upwards [S.exterior_limit hB] with x hx
    exact hx.comp hσ.tendsto_atTop
  intro φ hd hc
  have h₁ := moving_gradient_limit hm hb hw (fun j => (hf j).1) hu.1 ht hd hc
  have hb' (j : ℕ) (x : Space n) : ‖W j x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((T j).weight_nn x)]
    exact (hb j x).2
  have h₂ := moving_reaction_limit hm hb' hw hf ht
    (hd.continuous.integrable_of_hasCompactSupport hc) p q
  exact tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.const_mul l) (.of_forall fun j => he j φ hd hc)

end Weighted
