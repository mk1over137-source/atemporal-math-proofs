module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatOrder

@[expose] public section

/-! # Gaussian iteration with two soft obstacles

The discrete fixed point is constructed on the whole space. No smoothness
of a continuum solution or convergence of its gradient is assumed. -/

open Set Metric Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B θ a h r t s : ℝ} {x y e : V} {u v : V → ℝ}

/-- The radial density with variance 2h in each coordinate. -/
def heatDensity (h d : ℝ) : ℝ :=
  Real.exp (-(1/(4*h)) * d^2) /
    (Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ V : ℝ)/2)

theorem heatDensity_mass (hh : 0 < h) :
    (∫ z : V, heatDensity h ‖z‖) = 1 := by
  unfold heatDensity
  have hb : 0 < 1/(4*h) := by positivity
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    div_self (by positivity)]

theorem heatDensity_integrable (hh : 0 < h) :
    Integrable (fun z : V => heatDensity h ‖z‖) := by
  by_contra hn
  exact one_ne_zero ((heatDensity_mass hh).symm.trans (integral_undef hn))

theorem heatDensity_nonneg (hh : 0 < h) (d : ℝ) : 0 ≤ heatDensity h d := by
  unfold heatDensity
  positivity

theorem heatDensity_order (hh : 0 < h) : AntitoneOn (heatDensity h) (Ici 0) := by
  intro x hx y _ hxy
  unfold heatDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (by
    exact neg_nonpos.mpr (by positivity))

/-- Gaussian convolution of `u` with variance `2 * h` in each coordinate. -/
def heatAverage (h : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∫ z : V, heatDensity h ‖x-z‖ * u z

theorem heatAverage_translate (h : ℝ) (u : V → ℝ) (x : V) :
    heatAverage h u x = ∫ z : V, heatDensity h ‖z‖ * u (x-z) := by
  unfold heatAverage
  rw [← integral_sub_left_eq_self (fun z : V => heatDensity h ‖x-z‖ * u z) volume x]
  simp only [sub_sub_cancel]

/-- A 1-Lipschitz function with values in `[0, s]` and height order on displaced spheres. -/
structure HeatTrial (r t s : ℝ) (e : V) (u : V → ℝ) : Prop where
  lip : LipschitzWith 1 u
  bounds : ∀ x, u x ∈ Icc 0 s
  order : HeatOrdered r t e u

private theorem heat_int_mul (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    Integrable (fun z : V => heatDensity h ‖z‖ * u (x-z)) := by
  refine ((heatDensity_integrable hh).mul_const s).mono'
    ((heatDensity_integrable hh).1.mul
      (hu.lip.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg hh _) (hu.bounds _).1)]
  exact mul_le_mul_of_nonneg_left (hu.bounds _).2 (heatDensity_nonneg hh _)

private theorem heat_avg_lip (hh : 0 < h) (hu : HeatTrial r t s e u) :
    LipschitzWith 1 (heatAverage h u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, heatAverage_translate, heatAverage_translate,
    ← integral_sub (heat_int_mul hh hu x) (heat_int_mul hh hu y)]
  apply abs_integral_le_integral_abs.trans
  have ht := (heatDensity_integrable hh).mul_const (dist x y)
  have eq : (∫ z : V, heatDensity h ‖z‖ * dist x y) = dist x y := by
    rw [integral_mul_const,heatDensity_mass hh,one_mul]
  refine le_trans
    (integral_mono ((heat_int_mul hh hu x).sub (heat_int_mul hh hu y)).abs ht ?_) eq.le
  intro z
  dsimp
  rw [← mul_sub, abs_mul, abs_of_nonneg (heatDensity_nonneg hh _)]
  apply mul_le_mul_of_nonneg_left _ (heatDensity_nonneg hh _)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_sub_right] using
    hu.lip.dist_le_mul (x-z) (y-z)

theorem HeatTrial.average (hu : HeatTrial r t s e u) (hh : 0 < h) :
    HeatTrial r t s e (heatAverage h u) := by
  refine ⟨heat_avg_lip hh hu,fun x => ?_,hu.order.convolution (heatDensity_order hh) ?_⟩
  · rw [heatAverage_translate]
    constructor
    · exact integral_nonneg fun z => mul_nonneg (heatDensity_nonneg hh _) (hu.bounds _).1
    · have ht := (heatDensity_integrable hh).mul_const s
      have eq : (∫ z : V, heatDensity h ‖z‖ * s) = s := by
        rw [integral_mul_const,heatDensity_mass hh,one_mul]
      exact (integral_mono (heat_int_mul hh hu x) ht fun z =>
        mul_le_mul_of_nonneg_left (hu.bounds _).2 (heatDensity_nonneg hh _)).trans eq.le
  · intro x
    apply (integrable_comp_sub_left _ x).mp
    simpa only [sub_sub_cancel] using heat_int_mul hh hu x


private theorem heat_norm_lip (p : V) : LipschitzWith 1 (fun x : V => ‖x-p‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-p) (y-p)

/-- Clip a scalar between the two distance bounds at `x`. -/
def heatClamp (r t s : ℝ) (e : V) (x : V) (q : ℝ) :=
  min ‖x-(-t) • e‖ (max (s-‖x-r • e‖) q)

private theorem heat_clamp_lip (hu : HeatTrial r t s e u) :
    LipschitzWith 1 (fun x => heatClamp r t s e x (u x)) := by
  have h : LipschitzWith 1 (fun x : V => s-‖x-r • e‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left] using (heat_norm_lip (r • e)).dist_le_mul x y
  simpa only [max_self,heatClamp] using (heat_norm_lip ((-t) • e)).min (h.max hu.lip)

/-- Weighted average of the function and its clipped value, with weights `1` and `a`. -/
def heatBlend (a r t s : ℝ) (e : V) (u : V → ℝ) (x : V) :=
  (u x + a * heatClamp r t s e x (u x))/(1+a)

private theorem heat_blend_trial (ha : 0 ≤ a) (hu : HeatTrial r t s e u) :
    HeatTrial r t s e (heatBlend a r t s e u) := by
  refine ⟨?_,fun x => ?_,hu.order.update s ha⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx := hu.lip.dist_le_mul x y
    have hy := (heat_clamp_lip hu).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hx hy
    rw [NNReal.coe_one, one_mul, Real.dist_eq, heatBlend, heatBlend, ← sub_div,
      abs_div, abs_of_pos (by positivity : 0 < 1+a), div_le_iff₀ (by positivity),
      add_sub_add_comm, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ha]
    linarith only [hx,mul_le_mul_of_nonneg_left hy ha]
  · have hl : 0 ≤ heatClamp r t s e x (u x) :=
      le_min (norm_nonneg _) ((hu.bounds x).1.trans (le_max_right _ _))
    have hh : heatClamp r t s e x (u x) ≤ s :=
      (min_le_right _ _).trans (max_le (sub_le_self _ (norm_nonneg _)) (hu.bounds x).2)
    unfold heatBlend
    constructor
    · exact div_nonneg (add_nonneg (hu.bounds x).1 (mul_nonneg ha hl)) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      linarith only [(hu.bounds x).2,mul_le_mul_of_nonneg_left hh ha]

/-- The constants θ and a in the step are respectively m h and λ h. -/
def heatStep (B θ h a r t s : ℝ) (e : V) (u : V → ℝ) :=
  heatBlend a r t s e (heatAverage h u ∘ heatDrift B θ)

theorem HeatTrial.step (hu : HeatTrial r t s e u) (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hh : 0 < h) (ha : 0 ≤ a) (hr : r ∈ Icc (0 : ℝ) B)
    (ht : t ∈ Icc (0 : ℝ) B) (he : ‖e‖ = 1) :
    HeatTrial r t s e (heatStep B θ h a r t s e u) := by
  have hw := hu.average hh
  apply heat_blend_trial ha
  exact ⟨by simpa only [one_mul] using hw.lip.comp (heatDrift_lipschitz hB hθ),
    fun _ => hw.bounds _, hw.order.drift hB hθ hr ht he⟩

theorem HeatTrial.step_mono (hu : HeatTrial r t s e u) (hv : HeatTrial r t s e v)
    (hh : 0 < h) (ha : 0 ≤ a) (B θ : ℝ) (huv : u ≤ v) :
    heatStep B θ h a r t s e u ≤ heatStep B θ h a r t s e v := by
  intro x
  have hm : heatAverage h u (heatDrift B θ x) ≤ heatAverage h v (heatDrift B θ x) := by
    rw [heatAverage_translate,heatAverage_translate]
    exact integral_mono (heat_int_mul hh hu _) (heat_int_mul hh hv _) fun z =>
      mul_le_mul_of_nonneg_left (huv _) (heatDensity_nonneg hh _)
  exact div_le_div_of_nonneg_right
    (add_le_add hm (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl hm)) ha)) (by positivity)


theorem HeatTrial.limit {f : ℕ → V → ℝ} (hf : ∀ n, HeatTrial r t s e (f n))
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    HeatTrial r t s e u := by
  refine ⟨?_,fun x => isClosed_Icc.mem_of_tendsto (hl x)
    (Eventually.of_forall fun n => (hf n).bounds x),
    HeatOrdered.limit (fun n => (hf n).order) hl⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact le_of_tendsto_of_tendsto' ((hl x).dist (hl y)) tendsto_const_nhds
    (fun n => (hf n).lip.dist_le_mul x y)

theorem heatAverage_tendsto (hh : 0 < h) {f : ℕ → V → ℝ} (hf : ∀ n, HeatTrial r t s e (f n))
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) (x : V) :
    Tendsto (fun n => heatAverage h (f n) x) atTop (𝓝 (heatAverage h u x)) := by
  simp only [heatAverage_translate]
  apply tendsto_integral_of_dominated_convergence (fun z : V => heatDensity h ‖z‖ * s)
    (fun n => (heat_int_mul hh (hf n) x).1) ((heatDensity_integrable hh).mul_const s)
  · intro n
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg hh _) ((hf n).bounds _).1)]
    exact mul_le_mul_of_nonneg_left ((hf n).bounds _).2 (heatDensity_nonneg hh _)
  · filter_upwards with z
    exact tendsto_const_nhds.mul (hl (x-z))

theorem heatStep_tendsto (hh : 0 < h) {f : ℕ → V → ℝ} (hf : ∀ n, HeatTrial r t s e (f n))
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) (B θ a : ℝ) (x : V) :
    Tendsto (fun n => heatStep B θ h a r t s e (f n) x) atTop
      (𝓝 (heatStep B θ h a r t s e u x)) := by
  have ht := heatAverage_tendsto hh hf hl (heatDrift B θ x)
  have hp : Tendsto (fun n => heatClamp r t s e x (heatAverage h (f n) (heatDrift B θ x)))
      atTop (𝓝 (heatClamp r t s e x (heatAverage h u (heatDrift B θ x)))) :=
    tendsto_const_nhds.min (tendsto_const_nhds.max ht)
  exact (ht.add (hp.const_mul a)).div_const _

/-- Monotone iteration from zero gives a fixed point for the actual
normalized Gaussian step. -/
theorem heat_fixed_point (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hh : 0 < h) (ha : 0 ≤ a) (hr : r ∈ Icc (0 : ℝ) B)
    (ht : t ∈ Icc (0 : ℝ) B) (hs : 0 ≤ s) (he : ‖e‖ = 1) :
    ∃ u, HeatTrial r t s e u ∧ heatStep B θ h a r t s e u = u := by
  let S := heatStep B θ h a r t s e
  let f : ℕ → V → ℝ := fun n => S^[n] 0
  have hi (n : ℕ) : f (n+1) = S (f n) := Function.iterate_succ_apply' S n 0
  have hf (n : ℕ) : HeatTrial r t s e (f n) := by
    induction n with
    | zero =>
      change HeatTrial r t s e (fun _ => 0)
      refine ⟨?_,fun _ => ⟨le_rfl,hs⟩,fun _ _ _ _ _ _ => le_rfl⟩
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    | succ n ih =>
      rw [hi]
      exact ih.step hB hθ hh ha hr ht he
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact fun x => ((hf 1).bounds x).1
    | succ n ih =>
      have hk := (hf n).step_mono (hf (n+1)) hh ha B θ ih
      change S (f n) ≤ S (f (n+1)) at hk
      exact (hi n).le.trans (hk.trans (hi (n+1)).ge)
  let u : V → ℝ := fun x => ⨆ n, f n x
  have hl (x : V) : Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
    apply tendsto_atTop_ciSup (fun i j hij => hm hij x)
    exact ⟨s, by rintro _ ⟨n,rfl⟩; exact ((hf n).bounds x).2⟩
  refine ⟨u,HeatTrial.limit hf hl,?_⟩
  funext x
  have h₁ := heatStep_tendsto hh hf hl B θ a x
  have h₂ := (tendsto_add_atTop_iff_nat 1).mpr (hl x)
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  exact congrFun (hi n).symm x

end Neumann
