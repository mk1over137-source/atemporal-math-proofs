-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEquation
public import WeightedOptimal

@[expose] public section

/-! # The energy remainder for the Neumann equation

Test against the competitor and against the solution separately. Polarization
then identifies their energy difference up to the squared derivative error,
and the two supporting-line inequalities control the penalty difference.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter

variable {n : ℕ} {D : Domain n} {P : Profiles} {l : ℝ} {p q : Space n}
  {u v : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}

/-- Polarization for the Euclidean pairing on covectors. -/
private theorem pairGrad_polarization (A B : Space n →L[ℝ] ℝ) :
    2 * pairGrad A B = ‖B‖ ^ 2 + ‖A‖ ^ 2 - ‖B - A‖ ^ 2 := by
  let R := (InnerProductSpace.toDual ℝ (Space n)).symm
  rw [norm_sub_rev, ← R.norm_map (A - B), map_sub, norm_sub_sq_real,
    R.norm_map, R.norm_map, InnerProductSpace.toDual_symm_apply, pairGrad]
  ring

/-- Integrate the quadratic identity using only square integrability
on the ball. The mixed term is the difference of three integrable terms. -/
private theorem pairGrad_integral (hw : ∀ x, D.w x ≤ 1)
    {F : Space n → Space n →L[ℝ] ℝ} (hF : MemLp F 2 (volume.restrict (ball 0 D.B)))
    (hG : MemLp G 2 (volume.restrict (ball 0 D.B))) :
    2 * (∫ x, D.w x * pairGrad (F x) (G x)) =
      (∫ x, D.w x * ‖G x‖ ^ 2) + (∫ x, D.w x * ‖F x‖ ^ 2) -
      (∫ x, D.w x * ‖G x - F x‖ ^ 2) := by
  have hf := (weighted_bound hw hF.norm.integrable_sq (fun _ => sq_nonneg _)).1
  have hg := (weighted_bound hw hG.norm.integrable_sq (fun _ => sq_nonneg _)).1
  have hd := (weighted_bound hw (hG.sub hF).norm.integrable_sq (fun _ => sq_nonneg _)).1
  have he := integral_sub (hg.add hf) hd
  simp only [Pi.add_apply, Pi.sub_apply] at he
  rw [← integral_const_mul, ← integral_add hg hf, ← he]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [mul_left_comm, pairGrad_polarization, mul_sub, mul_add]

/-- Square integrability of both arguments controls the weighted hinge
without any range restriction on the competitor. -/
private theorem weighted_hinge_int (hw : ∀ x, D.w x ≤ 1)
    (hu : MemLp u 2 (volume.restrict (ball 0 D.B)))
    (hv : MemLp v 2 (volume.restrict (ball 0 D.B))) :
    Integrable (fun x => D.w x * max (u x - v x) 0 ^ 2) :=
  (weighted_bound hw ((hu.sub hv).sup MemLp.zero).integrable_sq (fun _ => sq_nonneg _)).1

/-- The vanishing weight allows arbitrary choices of the competitor outside the ball. -/
private theorem reaction_product_int (hw : ∀ x, D.w x ≤ 1) (hu : P.Good u)
    (hv : MemLp v 2 (volume.restrict (ball 0 D.B))) (p q : Space n) :
    Integrable (fun x => D.w x * reaction P p q u x * v x) := by
  have hb (x : Space n) : ‖D.w x * reaction P p q u x‖ ≤ P.s := by
    rw [norm_mul, Real.norm_of_nonneg (D.nn x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans (reaction_bound hu p q x)
  have hm := D.int.1.mul (reaction_cont P p q hu.1.continuous).aestronglyMeasurable
  apply ((integrable_ball_extension hv).bdd_mul hm (.of_forall hb)).congr
  filter_upwards with x
  by_cases hx : x ∈ ball (0 : Space n) D.B
  · rw [indicator_of_mem hx]
    rfl
  · simp [D.off x (le_of_not_gt (mt mem_ball_zero_iff.mpr hx))]

/-- Add the two scalar supporting-line inequalities before integration. -/
private theorem weighted_tangent {w : ℝ} (hw : 0 ≤ w) (L U a b : ℝ) :
    (w * max (L - a) 0 ^ 2 + w * max (a - U) 0 ^ 2) -
      (w * max (L - b) 0 ^ 2 + w * max (b - U) 0 ^ 2) ≤
        2 * (w * (max (L - a) 0 - max (a - U) 0) * b -
          w * (max (L - a) 0 - max (a - U) 0) * a) := by
  have hL := positive_tangent (L - a) (L - b)
  have hU := positive_tangent (a - U) (b - U)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hL hU) hw]

/-- The two squared losses have a common tangent estimate for every L² competitor. -/
private theorem penalty_tangent_ball (hw : ∀ x, D.w x ≤ 1) (hu : P.Good u)
    (hv : MemLp v 2 (volume.restrict (ball 0 D.B))) (p q : Space n) :
    penalty P D.w p q u - penalty P D.w p q v ≤
      2 * ((∫ x, D.w x * reaction P p q u x * v x) -
        (∫ x, D.w x * reaction P p q u x * u x)) := by
  have hf := (h1_lipschitz D hu.1).2.1
  have hL : MemLp (fun x => P.L ‖x - p‖) 2 (volume.restrict (ball 0 D.B)) := by
    simpa only [Function.comp_def, dist_eq_norm] using
      (h1_lipschitz D (P.hL.comp (LipschitzWith.dist_left p))).2.1
  have hU : MemLp (fun x => P.U ‖x - q‖) 2 (volume.restrict (ball 0 D.B)) := by
    simpa only [Function.comp_def, dist_eq_norm] using
      (h1_lipschitz D (P.hU.comp (LipschitzWith.dist_left q))).2.1
  have ha := weighted_hinge_int hw hL hf
  have hb := weighted_hinge_int hw hf hU
  have hc := weighted_hinge_int hw hL hv
  have hd := weighted_hinge_int hw hv hU
  have he := reaction_product_int hw hu hv p q
  have hg := reaction_product_int hw hu hf p q
  have h := integral_mono ((ha.add hb).sub (hc.add hd)) ((he.sub hg).const_mul 2)
    (fun x => weighted_tangent (D.nn x) (P.L ‖x - p‖) (P.U ‖x - q‖) (u x) (v x))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hs := integral_sub (ha.add hb) (hc.add hd)
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add ha hb, integral_add hc hd, integral_const_mul, integral_sub he hg] at h
  simpa only [penalty, loss, neg_sub_neg] using h

/-- Strong minimality from the Neumann equation. Every distributional H¹
competitor pays at least the squared distance between derivative fields. -/
theorem NeumannEquation.strong (he : NeumannEquation D P l p q u)
    (hw : ∀ x, D.w x ≤ 1) (hu : P.Good u) (hl : 0 ≤ l) (hv : BallWeak D.B v G) :
    cost P D.w l p q u + (∫ x, D.w x * ‖G x - fderiv ℝ u x‖ ^ 2) ≤
      (∫ x, D.w x * ‖G x‖ ^ 2) + l * penalty P D.w p q v := by
  have hf := (h1_lipschitz D hu.1).weak.2
  have hm := pairGrad_integral hw hf.2.1 hv.2.1
  have hs := pairGrad_integral hw hf.2.1 hf.2.1
  rw [he v G hv] at hm
  rw [he u _ hf] at hs
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, integral_zero] at hs
  have ht := penalty_tangent_ball hw hu hv.1 p q
  unfold cost energy
  linarith only [hm, hs, mul_le_mul_of_nonneg_left ht hl]

end Weighted
