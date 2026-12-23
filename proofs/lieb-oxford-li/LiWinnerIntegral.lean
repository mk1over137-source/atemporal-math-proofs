module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiWinner

@[expose] public section

/-!
# Integrated loss outside the Voronoi cell

Integrate the gradient comparison on measurable sets where some other site is closer,
then specialize to the complement of the closed Voronoi cell.
-/

open MeasureTheory Set
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.OneSided LiebOxford.Blueprint.T2

noncomputable section
namespace YongLi
variable {N : ℕ} {h : R3 → ℝ} {cap decay : ℝ}

local notation "ν" => Units.raw.space

/-- Any measurable region outside the nearest-site cell contributes to
Pálsson's losing term. Applies also to a cone cut by a strict bisector. -/
theorem gradient_integral_le_L (ht : TrialDensity h cap decay)
    {X : Config N} (hx : Function.Injective X) {i : Fin N} {A : Set R3}
    (ha : MeasurableSet A) (hd : ∀ y ∈ A, ∃ j, ‖X j-y‖ < ‖X i-y‖) :
    (1/6) * (∫ y in A, ‖siteResidualGradient h (X i) y‖^2 ∂ν) ≤ L h X i := by
  obtain ⟨hw, _, _, _, hi, _⟩ := T2.B.l5Config_of T2.A.trial ht (Fin.pos i) X hx
  have hm := (hw i).1.compl
  have hg := (integrable_indicator_iff hm).mpr (hi i).2.1
  rw [← integral_const_mul, ← integral_indicator ha, L, ← integral_indicator hm]
  apply integral_mono_of_nonneg _ hg
  · filter_upwards with y
    by_cases hy : y ∈ A
    · obtain ⟨j, hj⟩ := hd y hy
      rw [indicator_of_mem hy]
      exact gradient_le_losing_of_closer ht hj
    · rw [indicator_of_notMem hy]
      exact indicator_nonneg (fun z _ => losingDensity_nonneg ht X i z) y
  · filter_upwards with y
    exact indicator_nonneg (fun z _ => mul_nonneg (by norm_num) (sq_nonneg _)) y

/-- Li's gradient-only loss outside the ordinary closed Voronoi cell. -/
theorem voronoi_loss_le_L (ht : TrialDensity h cap decay) {X : Config N}
    (hx : Function.Injective X) (i : Fin N) :
    (1/6) * (∫ y in {y : R3 | ∀ j, ‖X i-y‖ ≤ ‖X j-y‖}ᶜ,
      ‖siteResidualGradient h (X i) y‖^2 ∂ν) ≤ L h X i := by
  apply gradient_integral_le_L ht hx
  · apply MeasurableSet.compl
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (by fun_prop) (by fun_prop)
  · intro y hy
    simpa only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] using hy
end YongLi
