-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Gaussian averaging in finite dimensions

Adapted from the reflection argument and normalized density in Mohan Kolli's
Neumann companion, `HeatOrder` and `HeatIteration`. The dimension and Lipschitz
bound are arbitrary. The order argument applies to bounded measurable data.
-/

noncomputable section

namespace Weighted

open Set Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

variable {n : ℕ} {r t c h s : ℝ} {x y e : Space n} {u v : Space n → ℝ} {K : ℝ≥0}

private theorem reflected_height {v a : Space n}
    (he : 0 ≤ ⟪v, e⟫_ℝ) (ha : 0 ≤ ⟪v, a⟫_ℝ) :
    ⟪(ℝ ∙ v)ᗮ.reflection a,e⟫_ℝ ≤ ⟪a,e⟫_ℝ := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    inner_neg_left, inner_sub_left, two_smul, inner_add_left, real_inner_smul_left]
  have h := mul_nonneg (div_nonneg ha (sq_nonneg ‖v‖)) he
  change -(⟪v,a⟫_ℝ / ‖v‖^2 * ⟪v,e⟫_ℝ +
    ⟪v,a⟫_ℝ / ‖v‖^2 * ⟪v,e⟫_ℝ - ⟪a,e⟫_ℝ) ≤ ⟪a,e⟫_ℝ
  linarith only [h]

private theorem swap_dist (R : Space n ≃ₗᵢ[ℝ] Space n) (hx : R x = y) (a : Space n) :
    ‖y - R a‖ = ‖x-a‖ := by
  rw [← hx, ← map_sub, R.norm_map]

private theorem conv_pair (hu : Ordered r t e u) {k : ℝ → ℝ}
    (hk : AntitoneOn k (Ici 0))
    (hc : c ∈ Icc (-t) r) (hh : ‖x‖ = ‖y‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) (a : Space n) :
    let R := (ℝ ∙ (x-y))ᗮ.reflection
    k ‖y-a‖ * u (c • e+a) + k ‖y-R a‖ * u (c • e+R a) ≤
    k ‖x-a‖ * u (c • e+a) + k ‖x-R a‖ * u (c • e+R a) := by
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  have hx : R x = y := Submodule.reflection_sub hh
  have hi : ∀ v, R (R v) = v := Submodule.reflection_reflection _
  have hy : R y = x := by rw [← hx, hi]
  have pos (v : Space n) (hv : ‖x-v‖ ≤ ‖y-v‖) : u (c • e+R v) ≤ u (c • e+v) := by
    have he : 0 ≤ ⟪x-y,e⟫_ℝ := by rw [inner_sub_left]; exact sub_nonneg.mpr hz
    have hn : 0 ≤ ⟪x-y,v⟫_ℝ := by
      have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rw [norm_sub_sq_real,norm_sub_sq_real,hh] at hv'
      rw [inner_sub_left]
      linarith only [hv']
    apply hu c hc
    · rw [add_sub_cancel_left,add_sub_cancel_left,R.norm_map]
    · rw [inner_add_left,inner_add_left]
      exact add_le_add le_rfl (reflected_height he hn)
  change k ‖y-a‖ * u (c • e+a) + k ‖y-R a‖ * u (c • e+R a) ≤
    k ‖x-a‖ * u (c • e+a) + k ‖x-R a‖ * u (c • e+R a)
  rw [swap_dist R hx, swap_dist R hy]
  rcases le_total ‖x-a‖ ‖y-a‖ with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr (hk (norm_nonneg _) (norm_nonneg _) h))
      (sub_nonneg.mpr (pos a h))]
  · have hp := pos (R a) (by rw [swap_dist R hx,swap_dist R hy]; exact h)
    rw [hi] at hp
    linarith only [mul_nonneg (sub_nonneg.mpr (hk (norm_nonneg _) (norm_nonneg _) h))
      (sub_nonneg.mpr hp)]

/-- Convolution with any nonincreasing radial kernel preserves all the
displaced-sphere comparisons, provided the defining integrals exist. -/
theorem Ordered.convolution (hu : Ordered r t e u) {k : ℝ → ℝ}
    (hk : AntitoneOn k (Ici 0))
    (hint : ∀ x : Space n, Integrable (fun a : Space n => k ‖x-a‖ * u a)) :
    Ordered r t e (fun x => ∫ a : Space n, k ‖x-a‖ * u a) := by
  intro c hc x y hh hz
  let p := c • e
  let R := (ℝ ∙ ((x-p)-(y-p)))ᗮ.reflection
  let F := fun z a : Space n => k ‖z-a‖ * u a
  obtain ⟨hi,hxi⟩ := double_integral R p (F x) (hint x)
  obtain ⟨hj,hyi⟩ := double_integral R p (F y) (hint y)
  have hle : (fun a : Space n => F y (p+a) + F y (p+R a)) ≤
      (fun a : Space n => F x (p+a) + F x (p+R a)) := by
    intro a
    have h := conv_pair hu hk hc hh
      (by rw [inner_sub_left,inner_sub_left]; exact sub_le_sub hz le_rfl) a
    change k ‖y-(p+a)‖ * u (p+a) + k ‖y-(p+R a)‖ * u (p+R a) ≤
      k ‖x-(p+a)‖ * u (p+a) + k ‖x-(p+R a)‖ * u (p+R a)
    simp only [← sub_sub]
    exact h
  have h := integral_mono hj hi hle
  rw [hyi,hxi] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

/-- The radial density with variance 2h in each coordinate. -/
def heatDensity (n : ℕ) (h d : ℝ) : ℝ :=
  Real.exp (-(1/(4*h)) * d^2) /
    (Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ (Space n) : ℝ)/2)

theorem heatDensity_mass (n : ℕ) (hh : 0 < h) :
    (∫ z : Space n, heatDensity n h ‖z‖) = 1 := by
  unfold heatDensity
  have hb : 0 < 1/(4*h) := by positivity
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    div_self (by positivity)]

theorem heatDensity_nonneg (n : ℕ) (hh : 0 < h) (d : ℝ) : 0 ≤ heatDensity n h d := by
  unfold heatDensity
  positivity

private theorem heatDensity_order (n : ℕ) (hh : 0 < h) : AntitoneOn (heatDensity n h) (Ici 0) := by
  intro x hx y _ hxy
  unfold heatDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (by
    exact neg_nonpos.mpr (by positivity))

/-- Gaussian convolution of `u` with variance `2 * h` in each coordinate. -/
def heatAverage (h : ℝ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ z : Space n, heatDensity n h ‖x-z‖ * u z

theorem heatAverage_translate (h : ℝ) (u : Space n → ℝ) (x : Space n) :
    heatAverage h u x = ∫ z : Space n, heatDensity n h ‖z‖ * u (x-z) := by
  unfold heatAverage
  rw [← integral_sub_left_eq_self
    (fun z : Space n => heatDensity n h ‖x-z‖ * u z) volume x]
  simp only [sub_sub_cancel]

theorem heatDensity_integrable (n : ℕ) (hh : 0 < h) :
    Integrable (fun z : Space n => heatDensity n h ‖z‖) :=
  integrable_of_integral_eq_one (heatDensity_mass n hh)

theorem heatDensity_shift_mass (hh : 0 < h) (x : Space n) :
    (∫ z : Space n, heatDensity n h ‖x - z‖) = 1 := by
  rw [integral_sub_left_eq_self (fun z : Space n => heatDensity n h ‖z‖) volume x,
    heatDensity_mass n hh]

theorem heatDensity_shift_int (hh : 0 < h) (x : Space n) :
    Integrable (fun z : Space n => heatDensity n h ‖x - z‖) :=
  integrable_of_integral_eq_one (heatDensity_shift_mass hh x)

/-- Order for the Gaussian transition on bounded measurable data. -/
theorem Ordered.transition (hu : Ordered r t e u) (hm : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ s) (hh : 0 < h) {T : Space n → Space n}
    (hT : ∀ v, Ordered r t e v → Ordered r t e (v ∘ T)) :
    Ordered r t e (heatAverage h u ∘ T) := by
  apply hT
  apply hu.convolution (heatDensity_order n hh)
  intro x
  have hi := heatDensity_shift_int hh x
  exact hi.mul_bdd hm.aestronglyMeasurable (.of_forall hb)

/-- A wider Gaussian absorbs the factor of linear growth. -/
private theorem gaussian_linear_bound (hh : 0 < h) (d : ℝ) :
    Real.exp (-(1 / (4 * h)) * d ^ 2) * d ≤
      Real.exp (2 * h) * Real.exp (-(1 / (8 * h)) * d ^ 2) := by
  have hd : d ≤ Real.exp (d ^ 2 / (8 * h) + 2 * h) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    linarith only [sq_nonneg (d - 4 * h), hh]
  refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem heatDensity_first_moment (n : ℕ) (hh : 0 < h) :
    Integrable (fun z : Space n => heatDensity n h ‖z‖ * ‖z‖) := by
  have hi : Integrable (fun z : Space n => Real.exp (-(1 / (8 * h)) * ‖z‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
    positivity
  have hj := (hi.const_mul (Real.exp (2 * h))).div_const
    ((Real.pi / (1 / (4 * h))) ^ ((Module.finrank ℝ (Space n) : ℝ) / 2))
  have hd := heatDensity_integrable n hh
  refine hj.mono' (hd.1.mul continuous_norm.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg n hh _) (norm_nonneg _)),
    heatDensity, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (gaussian_linear_bound hh _) (by positivity)

/-- Absolute convergence in the increment variable, even for unbounded Lipschitz data. -/
theorem heatAverage_integrable (hh : 0 < h) (hu : LipschitzWith K u) (x : Space n) :
    Integrable (fun z : Space n => heatDensity n h ‖z‖ * u (x-z)) := by
  have hd := heatDensity_integrable n hh
  have hi := ((heatDensity_first_moment n hh).mul_const (K : ℝ)).add (hd.mul_const |u x|)
  refine hi.mono' (hd.1.mul
    (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards with z
  have hb := hu.dist_le_mul (x-z) x
  rw [Real.dist_eq, dist_self_sub_left] at hb
  have ha := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hb)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatDensity_nonneg n hh _),
    Pi.add_apply, mul_assoc, mul_comm ‖z‖, ← mul_add]
  exact mul_le_mul_of_nonneg_left ha (heatDensity_nonneg n hh _)

/-- The two evaluations use the same Gaussian increment, so the bound is unchanged. -/
theorem heatAverage_lipschitz (hh : 0 < h) (hu : LipschitzWith K u) :
    LipschitzWith K (heatAverage h u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := heatAverage_integrable hh hu x
  have hy := heatAverage_integrable hh hu y
  rw [Real.dist_eq, heatAverage_translate, heatAverage_translate, ← integral_sub hx hy]
  apply abs_integral_le_integral_abs.trans
  have ht := (heatDensity_integrable n hh).mul_const
    ((K : ℝ) * dist x y)
  refine (integral_mono (hx.sub hy).abs ht ?_).trans_eq ?_
  · intro z
    dsimp
    rw [← mul_sub, abs_mul, abs_of_nonneg (heatDensity_nonneg n hh _)]
    apply mul_le_mul_of_nonneg_left _ (heatDensity_nonneg n hh _)
    simpa only [Real.dist_eq, dist_sub_right] using hu.dist_le_mul (x-z) (y-z)
  · rw [integral_mul_const, heatDensity_mass n hh, one_mul]

/-- The full Gaussian transition preserves the Lipschitz bound for nonexpansive drifts. -/
theorem transition_lipschitz (hh : 0 < h) (hu : LipschitzWith K u)
    {T : Space n → Space n} (hT : LipschitzWith 1 T) :
    LipschitzWith K (heatAverage h u ∘ T) := by
  simpa only [mul_one] using (heatAverage_lipschitz hh hu).comp hT

/-- Gaussian averaging preserves every closed interval for measurable data. -/
theorem heatAverage_bounds {a : ℝ} (hh : 0 < h) (hu : Measurable u)
    (hb : ∀ x, u x ∈ Icc a s) (x : Space n) : heatAverage h u x ∈ Icc a s := by
  have hi := heatDensity_shift_int hh x
  have hnorm (z : Space n) : ‖u z‖ ≤ max (-a) s := by
    rw [Real.norm_eq_abs, abs_le, neg_le]
    exact ⟨(neg_le_neg (hb z).1).trans (le_max_left _ _), (hb z).2.trans (le_max_right _ _)⟩
  have hj := hi.mul_bdd hu.aestronglyMeasurable (.of_forall hnorm)
  constructor
  · refine le_trans ?_ (integral_mono (hi.mul_const a) hj fun z =>
      mul_le_mul_of_nonneg_left (hb z).1 (heatDensity_nonneg n hh _))
    rw [integral_mul_const, heatDensity_shift_mass hh, one_mul]
  · refine (integral_mono hj (hi.mul_const s) fun z =>
      mul_le_mul_of_nonneg_left (hb z).2 (heatDensity_nonneg n hh _)).trans_eq ?_
    rw [integral_mul_const, heatDensity_shift_mass hh, one_mul]

/-- Gaussian averaging is monotone on the pointwise order of Lipschitz functions. -/
theorem heatAverage_mono {J : ℝ≥0} (hh : 0 < h) (hu : LipschitzWith K u)
    (hv : LipschitzWith J v) (huv : u ≤ v) : heatAverage h u ≤ heatAverage h v := by
  intro x
  rw [heatAverage_translate, heatAverage_translate]
  exact integral_mono (heatAverage_integrable hh hu x) (heatAverage_integrable hh hv x)
    fun z => mul_le_mul_of_nonneg_left (huv _) (heatDensity_nonneg n hh _)

/-- A common bound suffices to pass a pointwise limit through the transition. -/
theorem heatAverage_tendsto (hh : 0 < h) {f : ℕ → Space n → ℝ}
    (hm : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ s)
    (hl : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) (x : Space n) :
    Tendsto (fun j => heatAverage h (f j) x) atTop (𝓝 (heatAverage h u x)) := by
  have hi := heatDensity_shift_int hh x
  apply tendsto_integral_of_dominated_convergence (fun z => heatDensity n h ‖x-z‖ * s)
    (fun j => hi.1.mul (hm j).aestronglyMeasurable) (hi.mul_const s)
  · intro j
    filter_upwards with z
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (heatDensity_nonneg n hh _)]
    exact mul_le_mul_of_nonneg_left (hb j z) (heatDensity_nonneg n hh _)
  · filter_upwards with z
    exact tendsto_const_nhds.mul (hl z)

end Weighted
