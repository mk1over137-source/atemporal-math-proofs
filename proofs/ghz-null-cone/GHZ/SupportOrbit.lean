/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportSVD
public import GHZ.SupportAction
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Extract strictly positive support in a limiting right singular basis. -/

@[expose] public section

open Matrix Filter Topology
namespace ThreeLabel.Ternary
noncomputable section

open scoped Matrix.Norms.Elementwise in
/-- The unitary group is closed and every entry lies in the closed unit disk. -/
private theorem compact_unitaries : CompactSpace U3 := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M3) 1).of_isClosed_subset
    (isClosed_unitary (R := M3)) ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Matrix.norm_le_iff zero_le_one).mpr ?_
  intro i j
  have h := Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have e : ∑ k, ‖U i k‖ ^ 2 = 1 := row_energy (⟨U, hU⟩ : U3) i
  nlinarith only [h, e]

/-- Negative logarithms convert the singular values to weights of sum zero. -/
private theorem diagonal_weights (A : M3) (hA : ‖A.det‖ = 1) :
    ∃ (U V : U3) (a : Fin 3 → ℝ), (∑ i, a i) = 0 ∧
      U.val * A = (diagonal fun i => (Real.exp (-a i) : ℂ)) * V.val := by
  obtain ⟨U, V, d, hd, hp, h⟩ := diagonal_factors A hA
  refine ⟨U, V, fun i => -Real.log (d i), ?_, ?_⟩
  · rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i _ => (hd i).ne'), hp,
      Real.log_one, neg_zero]
  · simpa only [neg_neg, Real.exp_log (hd _)] using h

/-- Compare the varying coefficients simultaneously on the finite limiting support. -/
private theorem eventually_smaller {X : Tensor} {x y : ℕ → Tensor}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ i j k, X i j k ≠ 0 → ‖y n i j k‖ < ‖x n i j k‖ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hk : X i j k = 0
  · simp [hk]
  have h₁ := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx i) j) k).norm
  have h₂ := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy i) j) k).norm
  have lt : ‖(0 : Tensor) i j k‖ < ‖X i j k‖ := by simpa using norm_pos_iff.mpr hk
  exact (h₂.eventually_lt h₁ lt).mono fun _ hn _ => hn

/-- Each shrinking coefficient has positive total weight. -/
private theorem weight_pos {x : ℂ} {a b c : ℝ}
    (h : ‖(Real.exp (-a) : ℂ) * (Real.exp (-b) : ℂ) * (Real.exp (-c) : ℂ) * x‖ < ‖x‖) :
    0 < a + b + c := by
  simp only [← Complex.ofReal_mul, ← Real.exp_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have ht : Real.exp (-a + -b + -c) < 1 :=
    lt_of_mul_lt_mul_right (by rwa [one_mul]) (norm_nonneg x)
  linarith only [Real.exp_lt_one_iff.mp ht]

/-- A local unitary basis for each of the three legs. -/
private abbrev Frame := U3 × U3 × U3

/-- Apply a frame to all three legs of a tensor. -/
private def rotate (P : Frame) (X : Tensor) : Tensor := move P.1.val P.2.1.val P.2.2.val X

/-- The action is continuous even when both the bases and the tensor vary. -/
private theorem continuous_rotate :
    Continuous (fun p : Frame × Tensor => rotate p.1 p.2) := by
  let f (p : Frame × Tensor) := ((p.1.1.val, p.1.2.1.val, p.1.2.2.val), p.2)
  have hf : Continuous f := by
    unfold f
    exact (continuous_fst.fst.subtypeVal.prodMk
      (continuous_fst.snd.fst.subtypeVal.prodMk continuous_fst.snd.snd.subtypeVal)).prodMk
      continuous_snd
  refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
  have h := (continuous_move i j k).comp hf
  exact h

/-- A single late index supplies the weights in the limiting right singular bases. -/
theorem weighted_of_null {X : Tensor} (hx : X ∈ nullCone) :
    ∃ (U V W : U3) (a b c : Fin 3 → ℝ), (∑ i, a i) = 0 ∧ (∑ i, b i) = 0 ∧
      (∑ i, c i) = 0 ∧ Supported (move U.val V.val W.val X) a b c := by
  obtain ⟨Y, target, hy⟩ := mem_closure_iff_seq_limit.mp hx
  choose A B C ha hb hc orbit using target
  choose U U' a sa da using fun n => diagonal_weights (A n) (by rw [ha n, norm_one])
  choose V V' b sb db using fun n => diagonal_weights (B n) (by rw [hb n, norm_one])
  choose W W' c sc dc using fun n => diagonal_weights (C n) (by rw [hc n, norm_one])
  let p (n : ℕ) : Frame := (U n, V n, W n)
  let q (n : ℕ) : Frame := (U' n, V' n, W' n)
  let _ : CompactSpace U3 := compact_unitaries
  let _ : FirstCountableTopology M3 :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℂ))
  let _ : FirstCountableTopology U3 := IsInducing.subtypeVal.firstCountableTopology
  obtain ⟨⟨P, Q⟩, f, hf, hpq⟩ := CompactSpace.tendsto_subseq fun n => (p n, q n)
  have hl := (continuous_rotate.tendsto _).comp
    (hpq.fst_nhds.prodMk_nhds (hy.comp hf.tendsto_atTop))
  have hr := (continuous_rotate.tendsto _).comp
    (hpq.snd_nhds.prodMk_nhds (tendsto_const_nhds (x := X)))
  have hzero : rotate P 0 = 0 := by funext i j k; simp [rotate, move]
  rw [hzero] at hl
  obtain ⟨n, h⟩ := (eventually_smaller hr hl).exists
  refine ⟨Q.1, Q.2.1, Q.2.2, a (f n), b (f n), c (f n), sa _, sb _, sc _, ?_⟩
  intro i j k hn
  have hs : ‖rotate (p (f n)) (Y (f n)) i j k‖ < ‖rotate (q (f n)) X i j k‖ := h i j k hn
  simp only [p, q, rotate, ← orbit, move_mul, da, db, dc] at hs
  rw [← move_mul, move_diag] at hs
  exact weight_pos hs

end
end ThreeLabel.Ternary
