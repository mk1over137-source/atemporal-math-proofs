module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateLaw

@[expose] public section

/-!
# Fixed-center weak stationarity and the penalized minimum

The test direction is the difference of a competitor and the proposed
solution. A tangent inequality for the radial energy density turns the
weak identity into comparison against every admissible competitor.
-/

open Metric Set MeasureTheory
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B : ℝ} {n : ℕ} {f g : V → ℝ} {K L : ℝ≥0}

/-- Flux at the gradient of f paired with the gradient difference from f to g. -/
def platePair (n : ℕ) (f g : V → ℝ) (x : V) : ℝ :=
  let q := ‖fderiv ℝ f x‖
  (1 + ((n:ℝ)+1) * plateSlope q / q) *
    (fderiv ℝ g x ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x)) - q^2)

theorem plateH_tangent (p q : ℝ) : (p-q)*plateSlope q ≤ plateH p - plateH q := by
  have hc := plateSlope_smooth.continuous
  rcases le_total q p with h|h
  · have hi := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := plateSlope q) (μ := volume))
      (hc.intervalIntegrable q p) (fun _ ht => plateSlope_mono ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    unfold plateH
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 1 p)
      (hc.intervalIntegrable 1 q)]
    exact hi
  · have hi := intervalIntegral.integral_mono_on h (hc.intervalIntegrable p q)
      (intervalIntegrable_const (c := plateSlope q) (μ := volume))
      (fun _ ht => plateSlope_mono ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    have he : plateH q - plateH p = ∫ t in p..q, plateSlope t :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 1 q)
        (hc.intervalIntegrable 1 p)
    linarith only [he,hi]

private theorem plate_scalar (n : ℕ) {q p d : ℝ} (hq : 0 ≤ q) (hd : d ≤ p*q) :
    plateLaw n q + (1 + ((n:ℝ)+1) * plateSlope q / q) * (d - q^2) ≤ plateLaw n p := by
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  have hs := plateSlope_nonneg q
  have hc : 0 ≤ 1 + ((n:ℝ)+1) * plateSlope q / q := by positivity
  have ht := mul_le_mul_of_nonneg_left (plateH_tangent p q) hn
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hd _) hc) _).trans
  have hi : (1 + ((n:ℝ)+1) * plateSlope q / q) * (p*q - q^2) =
      p*q - q^2 + ((n:ℝ)+1) * ((p-q)*plateSlope q) := by
    rcases hq.eq_or_lt with h|h
    · subst q
      simp [plateSlope_zero zero_le_one]
    · field_simp
  rw [hi]
  unfold plateLaw
  linarith only [ht, sq_nonneg (p-q)]

theorem platePair_le (n : ℕ) (f g : V → ℝ) (x : V) :
    plateDensity n f x + platePair n f g x ≤ plateDensity n g x := by
  apply plate_scalar n (norm_nonneg _)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  simpa only [LinearIsometryEquiv.norm_map] using
    (fderiv ℝ g x).le_opNorm ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x))

theorem plateScore_le_of_weak (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hi : IntegrableOn (platePair n f g) (ball (0:V) B))
    (hz : (∫ x in ball (0:V) B, platePair n f g x) = 0) :
    plateScore n B f ≤ plateScore n B g := by
  rw [plateScore_int hf,plateScore_int hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := plateDensity_int hf B n
  have hb := plateDensity_int hg B n
  have h := integral_mono (ha.add hi) hb (platePair_le n f g)
  simp only [Pi.add_apply] at h
  rw [integral_add ha hi,hz,add_zero] at h
  exact h


/-- The pairing is integrable for arbitrary Lipschitz trials. The quotient
in the constitutive factor vanishes when the slope is at most one. -/
theorem platePair_integrable (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (B : ℝ) (n : ℕ) : IntegrableOn (platePair n f g) (ball (0:V) B) := by
  let A := 1 + ((n:ℝ)+1) * plateSlope K
  have hm : Measurable (platePair n f g) := by
    have hq := (measurable_fderiv ℝ f).norm
    have hs := plateSlope_smooth.continuous.measurable.comp hq
    have hv := (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp
      (measurable_fderiv ℝ f)
    have hp : Continuous (fun z : (V →L[ℝ] ℝ) × V => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hd := hp.measurable.comp ((measurable_fderiv ℝ g).prodMk hv)
    exact (measurable_const.add ((measurable_const.mul hs).div hq)).mul
      (hd.sub (hq.pow_const 2))
  refine (integrableOn_const (C := A * ((L:ℝ)*K + (K:ℝ)^2)) measure_ball_lt_top.ne).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  let q := ‖fderiv ℝ f x‖
  have hq : 0 ≤ q := norm_nonneg _
  have hk : q ≤ (K:ℝ) := norm_fderiv_le_of_lipschitz ℝ hf
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  have hs := plateSlope_nonneg q
  have hA : ‖1 + ((n:ℝ)+1) * plateSlope q / q‖ ≤ A := by
    rw [Real.norm_of_nonneg (by positivity)]
    apply add_le_add_right
    rcases le_total q 1 with h|h
    · rw [plateSlope_zero h,mul_zero,zero_div]
      exact mul_nonneg hn (plateSlope_nonneg _)
    · exact (div_le_self (mul_nonneg hn hs) h).trans
        (mul_le_mul_of_nonneg_left (plateSlope_mono hk) hn)
  have ha : 0 ≤ A := add_nonneg zero_le_one (mul_nonneg hn (plateSlope_nonneg _))
  unfold platePair
  dsimp only
  rw [norm_mul]
  apply mul_le_mul hA _ (norm_nonneg _) ha
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply ((fderiv ℝ g x).le_opNorm _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hg) hk hq L.coe_nonneg
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hq hk 2

end Neumann
