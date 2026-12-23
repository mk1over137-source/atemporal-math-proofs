-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEquation

@[expose] public section

/-! # Passing from compact ambient tests to all distributional tests -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff

variable {P : Profiles} {p q : Space n} {u v : Space n → ℝ} {D : Domain n}
  {G : Space n → Space n →L[ℝ] ℝ} {l : ℝ}

private theorem mul_weight_L2 (hw : ∀ x, D.w x ≤ 1) {f : Space n → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 D.B))) :
    MemLp (fun x => D.w x * f x) 2 (volume.restrict (ball 0 D.B)) := by
  apply hf.norm.mono' (D.int.1.restrict.mul hf.aestronglyMeasurable)
  filter_upwards with x
  change ‖D.w x * f x‖ ≤ ‖f x‖
  rw [norm_mul, Real.norm_of_nonneg (D.nn x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw x)

theorem integral_pairGrad (hw : ∀ x, D.w x ≤ 1) {F : Space n → Space n →L[ℝ] ℝ}
    (hf : MemLp F 2 (volume.restrict (ball 0 D.B)))
    (hg : MemLp G 2 (volume.restrict (ball 0 D.B))) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    (∫ x, D.w x * pairGrad (F x) (G x)) =
      ∑ i, ∫ x in ball 0 D.B, D.w x * F x (b i) * G x (b i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hz : ∀ x ∉ ball (0 : Space n) D.B, D.w x * pairGrad (F x) (G x) = 0 := by
    intro x hx
    rw [D.off x (le_of_not_gt (mt mem_ball_zero_iff.mpr hx)), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp_rw [pairGrad_sum, Finset.mul_sum, ← mul_assoc]
  apply integral_finsetSum
  intro i _
  let L := ContinuousLinearMap.apply ℝ ℝ (b i)
  exact (mul_weight_L2 hw (hf.continuousLinearMap_comp L)).integrable_mul
    (hg.continuousLinearMap_comp L)

private theorem recover_test (hB : 0 < D.B) (h : BallWeak D.B v G) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∫ x in ball 0 D.B, (f x - v x) ^ 2) ≤ ε ∧
      (∫ x in ball 0 D.B, ‖fderiv ℝ f x - G x‖ ^ 2) ≤ ε := by
  let V := (ball 0 D.B).indicator v
  have he : V =ᵐ[volume.restrict (ball 0 D.B)] v := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact indicator_of_mem hx _
  have hs : WeakH1 D V G := by
    refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_ball).mpr h.1.aestronglyMeasurable,
      (memLp_congr_ae he).mpr h.1, h.2.1, ?_⟩
    intro φ hd hc ht a
    refine (h.2.2 φ hd hc ht a).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [he] with x hx
    rw [hx]
  obtain ⟨f, hd, hc, ha, hb⟩ := hs.recovery hB hε
  refine ⟨f, hd, hc, le_trans (le_of_eq (integral_congr_ae ?_)) ha, hb⟩
  filter_upwards [he] with x hx
  rw [hx]

private theorem rhs_ball (D : Domain n) (a v : Space n → ℝ) :
    (∫ x, D.w x * a x * v x) = ∫ x in ball 0 D.B, D.w x * a x * v x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [D.off x (le_of_not_gt (mt mem_ball_zero_iff.mpr hx)), zero_mul, zero_mul]

/-- The ambient tests may meet the boundary. Strong approximation therefore
gives the weak equation against every H¹ test, including constants. -/
theorem WeightedEquation.neumann (he : WeightedEquation D.w P l p q u) (hB : 0 < D.B)
    (hw : ∀ x, D.w x ≤ 1) (hu : P.Good u) : NeumannEquation D P l p q u := by
  intro v G hv
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) D.B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := (h1_lipschitz D hu.1).2.2.1
  have hr : MemLp (reaction P p q u) 2 (volume.restrict (ball 0 D.B)) :=
    MemLp.of_bound (reaction_cont P p q hu.1.continuous).aestronglyMeasurable P.s
      (.of_forall (reaction_bound hu p q))
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hd hc ha hb using fun j => recover_test hB hv (hp j)
  have hf (j : ℕ) : H1 D (f j) (fderiv ℝ (f j)) := by
    obtain ⟨J, hJ⟩ := (hd j).lipschitzWith_of_hasCompactSupport (hc j) (by simp)
    exact h1_lipschitz D hJ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have ht (i : Fin n) := tendsto_pairing (ContinuousLinearMap.apply ℝ ℝ (b i))
    (mul_weight_L2 hw (hi.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (b i))))
    (fun j => (hf j).2.2.1) hv.2.1 hε hb
  have hq := tendsto_pairing (ContinuousLinearMap.id ℝ ℝ) (mul_weight_L2 hw hr)
    (fun j => (hf j).2.1) hv.1 hε (by simpa only [Real.norm_eq_abs, sq_abs] using ha)
  rw [integral_pairGrad hw hi hv.2.1, rhs_ball]
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ (fun i _ => ht i))
    (hq.const_mul l)
  filter_upwards with j
  have hh : (∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ (f j) x)) =
      l * ∫ x, D.w x * reaction P p q u x * f j x := by
    refine (he _ ((hd j).of_le (by simp)) (hc j)).trans ?_
    simp only [mul_right_comm (D.w _) (f j _)]
  rw [integral_pairGrad hw hi (hf j).2.2.1, rhs_ball] at hh
  exact hh

end Weighted
