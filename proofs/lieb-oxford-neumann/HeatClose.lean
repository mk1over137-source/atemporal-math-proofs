module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatCostBase
public import HeatSmooth

@[expose] public section

/-! # Comparing the whole-space penalty to the original problem

A uniform modulus for Gaussian averaging controls the two fixed pole
values after smoothing. On the ball the drift is the identity and the
confinement weight is one. -/

open Set Metric Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h r t s : ℝ} {x y e : V} {u : V → ℝ}

private theorem heatDensity_first (hh : 0 < h) (z : ℝ) (hz : 0 ≤ z) :
    heatDensity h z * z ≤ heatDensity h z * Real.sqrt h +
      heatDensity (2*h) z * (heatInflate * Real.sqrt h) := by
  rcases le_total z (Real.sqrt h) with h₀ | h₀
  · refine (mul_le_mul_of_nonneg_left h₀ (heatDensity_nonneg hh _)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (heatDensity_nonneg (by positivity) _)
      (mul_nonneg heatInflate_pos.le (Real.sqrt_nonneg _)))
  · have hs : h ≤ z^2 := (Real.sq_sqrt hh.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2)
    apply le_trans _ (le_add_of_nonneg_left
      (mul_nonneg (heatDensity_nonneg hh _) (Real.sqrt_nonneg _)))
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ heatDensity h z * z * z^2 :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (heatDensity_nonneg hh _) hz)
      _ = heatDensity h z * z^3 := by ring
      _ ≤ _ := (heatDensity_third hh z hz).trans_eq (by ring)

theorem heatAverage_modulus (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    |u x - heatAverage h u x| ≤ (1+heatInflate) * Real.sqrt h := by
  have hk := heatDensity_shift_int hh x
  have ht : Integrable (fun y => heatDensity h ‖x-y‖ * u y) := by
    refine (hk.mul_const s).mono' (hk.1.mul hu.lip.continuous.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg hh _) (hu.bounds y).1)]
    exact mul_le_mul_of_nonneg_left (hu.bounds y).2 (heatDensity_nonneg hh _)
  have hx : u x - heatAverage h u x =
      ∫ y : V, heatDensity h ‖x-y‖ * u x - heatDensity h ‖x-y‖ * u y := by
    rw [integral_sub (hk.mul_const _) ht,integral_mul_const,heatDensity_shift_mass hh,
      one_mul,heatAverage]
  rw [hx]
  let p := fun y : V => heatDensity h ‖x-y‖ * Real.sqrt h
  let q := fun y : V => heatDensity (2*h) ‖x-y‖ * (heatInflate * Real.sqrt h)
  have hp : Integrable p := hk.mul_const _
  have hq : Integrable q := (heatDensity_shift_int (by positivity : 0 < 2*h) x).mul_const _
  have hr : Integrable (fun y => p y + q y) := hp.add hq
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (((hk.mul_const (u x)).sub' ht).abs) hr ?_).trans_eq ?_)
  · intro y
    have hl := hu.lip.dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at hl
    dsimp only
    rw [← mul_sub,abs_mul,abs_of_nonneg (heatDensity_nonneg hh _)]
    exact (mul_le_mul_of_nonneg_left hl (heatDensity_nonneg hh _)).trans
      (heatDensity_first hh _ (norm_nonneg _))
  · rw [integral_add hp hq]
    unfold p q
    rw [integral_mul_const,integral_mul_const,heatDensity_shift_mass hh,
      heatDensity_shift_mass (by positivity : 0 < 2*h)]
    ring

theorem heatAverage_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (r t s : ℝ) (e : V) (u : V → ℝ),
      HeatTrial r t s e u → ∀ x, |u x - heatAverage h u x| ≤ ε := by
  have ht : Tendsto (fun h : ℝ => (1+heatInflate)*Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      (1+heatInflate)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hε)] with h hh he
  intro r t s e u hu x
  exact (heatAverage_modulus hh hu x).trans (le_of_lt he)


private theorem heat_close_sq (hu : HeatTrial r t s e u) (x y : V) :
    (u x-u y)^2 ≤ s^2 := by
  rw [sq_le_sq,abs_of_nonneg ((hu.bounds x).1.trans (hu.bounds x).2),abs_le]
  have h := hu.bounds x
  have k := hu.bounds y
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem heatDir_integrable (hB : 0 < B) (hm : 0 < m) (hh : 0 < h)
    (hu : HeatTrial r t s e u) :
    Integrable (fun x : V => heatWeight B m ‖x‖ * ((∫ y : V,
      heatDensity h ‖heatDrift B (m*h) x-y‖ * (u x-u y)^2)/(2*h))) := by
  let F := fun (x y : V) => heatDensity h ‖heatDrift B (m*h) x-y‖ * (u x-u y)^2
  have hn (x y : V) : 0 ≤ F x y :=
    mul_nonneg (heatDensity_nonneg hh _) (sq_nonneg _)
  have hD : Continuous (heatDrift B (m*h)) := by
    have hp := (heatProj_lipschitz hB).continuous
    unfold heatDrift
    fun_prop
  have hU := hu.lip.continuous
  have hc : Continuous (fun z : V × V => F z.1 z.2) := by
    unfold F heatDensity
    fun_prop
  have hk : StronglyMeasurable (fun x => ∫ y, F x y) :=
    hc.stronglyMeasurable.integral_prod_right'
  refine ((heatWeight_moments hB hm).1.mul_const (s^2/(2*h))).mono'
    ((heatWeight_continuous B m).stronglyMeasurable.mul
      (hk.measurable.div_const (2*h)).stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards with x
  have hw := heatWeight_nonneg B m ‖x‖
  have hf : 0 ≤ ∫ y, F x y := integral_nonneg (hn x)
  rw [Real.norm_of_nonneg (mul_nonneg hw (div_nonneg hf (by positivity)))]
  apply mul_le_mul_of_nonneg_left _ hw
  apply div_le_div_of_nonneg_right _ (by positivity)
  let p := heatDrift B (m*h) x
  let K := fun y : V => heatDensity h ‖p-y‖ * s^2
  have ht : Integrable K := (heatDensity_shift_int hh p).mul_const _
  have hb (y : V) : F x y ≤ K y :=
    mul_le_mul_of_nonneg_left (heat_close_sq hu x y) (heatDensity_nonneg hh _)
  have hi : Integrable (F x) := by
    refine ht.mono' ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hn x y)]
    exact hb y
  refine (integral_mono hi ht hb).trans_eq ?_
  unfold K
  rw [integral_mul_const,heatDensity_shift_mass hh,one_mul]

private theorem heat_weight_ball (m : ℝ) (hx : x ∈ ball (0 : V) B) :
    heatWeight B m ‖x‖ = 1 := by
  have h := sub_nonpos.mpr (mem_ball_zero_iff.mp hx).le
  simp [heatWeight,max_eq_left h]

private theorem heat_drift_ball (θ : ℝ) (hx : x ∈ ball (0 : V) B) :
    heatDrift B θ x = x := by
  rw [heatDrift,heatProj,ite_eq_left (mem_ball_zero_iff.mp hx).le,← add_smul,
    sub_add_cancel,one_smul]

/-- Each of the two nonnegative terms of the global functional
controls the corresponding quantity on the ball. -/
theorem heat_lower (hB : 0 < B) (hm : 0 < m) (hh : 0 < h)
    (hu : HeatTrial r t s e u) :
    dirichlet B (heatAverage h u) ≤ 3/(4*Real.pi)*heatDir B m h u ∧
    (∫ z in ball (0:V) B, heatObstacle s r t e z (u z)) ≤ heatPenalty B m s r t e u := by
  constructor
  · refine (heatAverage_energy hh hu B).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold heatDir
    refine le_trans ?_ (setIntegral_le_integral (s := ball (0:V) B)
      (heatDir_integrable hB hm hh hu) ?_)
    · apply le_of_eq
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [heat_weight_ball m hx,heat_drift_ball _ hx,one_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [sub_sq_comm (u y) (u x)]
    · filter_upwards with x
      exact mul_nonneg (heatWeight_nonneg _ _ _) (div_nonneg
        (integral_nonneg fun _ => mul_nonneg (heatDensity_nonneg hh _) (sq_nonneg _))
        (by positivity))
  · have hi := (heatObstacle_split r t e (fun z => heatWeight_nonneg B m ‖z‖)
      (heatWeight_moments hB hm).1 hu.lip.continuous hu.bounds).1
    unfold heatPenalty
    refine le_trans ?_ (setIntegral_le_integral (s := ball (0:V) B) hi ?_)
    · apply le_of_eq
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [heat_weight_ball m hx, one_mul]
    · filter_upwards with x
      exact mul_nonneg (heatWeight_nonneg _ _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Neumann
