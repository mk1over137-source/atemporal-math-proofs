module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiMassTrial
public import LiClosure

@[expose] public section

/-!
Connection of Yong Li §3 to the smooth-law closure.
The oscillation bounds, spatial tail dominance and reserve are explicit inputs.
Measurability and integrability of the negative terms and the capped loss
follow directly from the density hypotheses.
-/
open MeasureTheory Set Metric Filter
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- The directed oscillation depends measurably on the base point. -/
theorem mass_pdir_measurable (hh : PositiveDensity h cap decay) (e B : ℝ) :
    Measurable (Pdir e B h) := by
  have hm := hh.smooth.continuous.measurable
  apply StronglyMeasurable.measurable
  unfold Pdir
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry ratio scale weight
  fun_prop

/-- The capped excess is a measurable function of the base point. -/
theorem mass_excess_measurable (hh : PositiveDensity h cap decay) :
    Measurable (excess h) := by
  have hm := hh.smooth.continuous.measurable
  apply Measurable.min measurable_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry ratio scale weight
  fun_prop

/-- The excess is nonnegative, including when the cap is active. -/
theorem mass_excess_nn (h : R3 → ℝ) (x : R3) : 0 ≤ excess h x :=
  le_min (by norm_num) (integral_nonneg fun _ => le_max_right _ _)

/-- The integral of the Coulomb kernel bounds the negative directed oscillation on each ball. -/
theorem mass_neg_upper (hh : PositiveDensity h cap decay) (x : R3) {B : ℝ}
    (hB : 0 ≤ B) :
    Pdir (-1) B h x ≤ ∫ u in ball (0 : R3) B, ‖u‖⁻¹ ∂ν := by
  have hi : IntegrableOn (fun u : R3 => ‖u‖⁻¹) (ball (0 : R3) B) ν := by
    rw [IntegrableOn, Units.space, Measure.restrict_smul]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    simpa [IntegrableOn] using integrableOn_ball_inv_norm_sub 0 0 B
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  · apply ae_of_all
    intro u
    change max _ 0 ^ 2 / ‖u‖ ≤ ‖u‖⁻¹
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) ?_
    have hc : 0 ≤ min (ratio h x u) (B^3/‖u‖^3) :=
      le_min (div_nonneg (hh.pos _).le (hh.pos _).le) (by positivity)
    exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

/-- A bounded nonnegative observable has integrable density-weighted moment for a trial
density. -/
theorem mass_moment_bdd (ht : TrialDensity h cap decay)
    {f : R3 → ℝ} (hf : Measurable f) {M : ℝ} (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ M) :
    Integrable (moment h f) ν := by
  have hh := ht.1
  have hm := hh.smooth.continuous.measurable
  refine (ht.power_integrable.mul_const M).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold moment weight
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · change ‖h x * (weight h x * f x)‖ ≤ h x ^ (4/3:ℝ) * M
    rw [Real.norm_of_nonneg (mul_nonneg (hh.pos x).le (mul_nonneg (weight_pos hh x).le (hlo x)))]
    rw [← mul_assoc,weight,show (4/3:ℝ) = 1 + 1/3 by norm_num, Real.rpow_add (hh.pos x),
      Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hhi x)
      (mul_nonneg (hh.pos x).le (weight_pos hh x).le)

/-- Negative directed oscillations at nonnegative radii have integrable weighted moments. -/
theorem mass_neg_int (ht : TrialDensity h cap decay) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (moment h (Pdir (-1) B h)) ν :=
  mass_moment_bdd ht (mass_pdir_measurable ht.1 _ _) (fun x => pdir_nn h x _ _)
    (fun x => mass_neg_upper ht.1 x hB)

/-- The capped loss has an integrable weighted moment. -/
theorem mass_absorb_int (ht : TrialDensity h cap decay) :
    Integrable (moment h (absorb h)) ν := by
  apply mass_moment_bdd ht _ _ (fun _ => min_le_left _ _)
  · have hp := mass_pdir_measurable ht.1 1 (17/5)
    have he := mass_excess_measurable ht.1
    fun_prop
  · intro x
    have he := mass_excess_nn h x
    apply le_min <;> positivity

/-- Square root of the positive directed oscillation at the outer cutoff. -/
def positiveAmp (h : R3 → ℝ) (x : R3) := √(Pdir 1 (17/5) h x)

/-- A spatial lower bound for the tail integral at x. Varying the trial
parameter separately on each cell incurs no selection issue because the
numerical certificate supplies a single trial there. -/
def CellDominance (z F : ℝ) : Prop :=
  0 ≤ F ∧ ∃ v : ℕ → ℕ → ℝ,
    (∀ i < 96, ∀ j < 96, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      LiMass.Grid.lower i j l z ≤ v i j) ∧
    (∑ i ∈ Finset.range 96, ∑ j ∈ Finset.range 96, v i j) ≤ F

/-- Combine cell dominance, the positive oscillation bound and the tail cost in one integrated
loss estimate. -/
theorem tail_from_averages (ht : TrialDensity h cap decay)
    {j k : ℝ} {F : R3 → ℝ}
    (hP : Integrable (moment h (Pdir 1 (17/5) h)) ν)
    (hJ : (∫ x, moment h (Pdir 1 (17/5) h) x ∂ν) ≤ V (17/5)*j)
    (hF : ∀ x, CellDominance (positiveAmp h x) (F x))
    (hT : Integrable (moment h (fun x => excess h x * F x)) ν)
    (hK : (∫ x, moment h (fun x => excess h x * F x) x ∂ν) ≤ k) :
    (∫ x, moment h (absorb h) x ∂ν) ≤ 0.008*raw.power h + 4.4*V (17/5)*j + 64000*k := by
  have h0 := ht.power_integrable.const_mul 0.008
  have h1 := hP.const_mul 4.4
  have h2 := hT.const_mul 64000
  refine (integral_mono (mass_absorb_int ht) ((h0.add h1).add h2) (fun x => ?_)).trans ?_
  · obtain ⟨hn,v,hv,hsum⟩ := hF x
    have hl := LiMass.Grid.certified (Real.sqrt_nonneg _) hn v hv hsum
    have hp := LiMass.absorb (mass_excess_nn h x) hl
    rw [Real.sq_sqrt (pdir_nn _ _ _ _)] at hp
    have hw := mul_le_mul_of_nonneg_left hp (mul_nonneg (ht.1.pos x).le (weight_pos ht.1 x).le)
    simp only [Pi.add_apply,moment,absorb,weight]
    rw [show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add (ht.1.pos x),Real.rpow_one]
    unfold weight at hw
    linarith only [hw]
  · rw [integral_add' (h0.add h1) h2, integral_add' h0 h1,
         integral_const_mul,integral_const_mul,integral_const_mul]
    unfold Units.power
    linarith only [hJ,hK]

/-- Assemble both negative oscillation estimates and the integrated loss under the reserve
constraint. -/
theorem density_from_averages (ht : TrialDensity h cap decay)
    {j k : ℝ} (hj : 0 ≤ j) (hR : j+k ≤ reserve h)
    (h1 : (∫ x, moment h (Pdir (-1) (5/4) h) x ∂ν) ≤ V (5/4)*j)
    (h2 : (∫ x, moment h (Pdir (-1) (5/2) h) x ∂ν) ≤ V (5/2)*j)
    {F : R3 → ℝ}
    (hP : Integrable (moment h (Pdir 1 (17/5) h)) ν)
    (hJ : (∫ x, moment h (Pdir 1 (17/5) h) x ∂ν) ≤ V (17/5)*j)
    (hF : ∀ x, CellDominance (positiveAmp h x) (F x))
    (hT : Integrable (moment h (fun x => excess h x * F x)) ν)
    (hK : (∫ x, moment h (fun x => excess h x * F x) x ∂ν) ≤ k) :
    DensityEstimates h :=
  ⟨j,k,hj,hR,mass_neg_int ht (by norm_num),h1,mass_neg_int ht (by norm_num),h2,
    mass_absorb_int ht,tail_from_averages ht hP hJ hF hT hK⟩

end YongLi
