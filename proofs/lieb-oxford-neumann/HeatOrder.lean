module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PoleLimit

@[expose] public section

/-! # Angular order under the radial drift

The drift interpolates between the identity and projection onto the closed ball.
To compare the images of a pair on a displaced sphere, the center of the
comparison sphere is allowed to move towards zero. -/

open Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B θ c r t s : ℝ} {x y p e : V} {u : V → ℝ}

/-- Height order on every sphere centered on the segment between the poles. -/
def HeatOrdered (r t : ℝ) (e : V) (u : V → ℝ) : Prop :=
  ∀ c ∈ Icc (-t) r, ∀ x y : V, ‖x - c • e‖ = ‖y - c • e‖ →
    ⟪y,e⟫_ℝ ≤ ⟪x,e⟫_ℝ → u y ≤ u x

/-- Radial projection onto the closed ball of radius `B` about the origin. -/
def heatProj (B : ℝ) (x : V) : V :=
  if ‖x‖ ≤ B then x else (B / ‖x‖) • x

/-- Interpolate between a point and its projection onto the ball with parameter `θ`. -/
def heatDrift (B θ : ℝ) (x : V) : V :=
  (1 - θ) • x + θ • heatProj B x

private theorem proj_out (hB : 0 < B) (hx : B < ‖x‖) :
    ‖heatProj B x‖ = B := by
  have h := hB.trans hx
  rw [heatProj, ite_eq_right hx.not_ge, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ h.ne']

theorem heatProj_bound (hB : 0 < B) (x : V) : ‖heatProj B x‖ ≤ B := by
  rcases le_or_gt ‖x‖ B with h|h
  · rwa [heatProj, ite_eq_left h]
  · exact (proj_out hB h).le

private theorem proj_variation (hB : 0 < B) (hp : ‖p‖ ≤ B) (x : V) :
    ⟪x - heatProj B x, p - heatProj B x⟫_ℝ ≤ 0 := by
  rcases le_or_gt ‖x‖ B with hx|hx
  · simp [heatProj, hx]
  have h := hB.trans hx
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm x p)
  have h1 : ⟪x,p⟫_ℝ ≤ ‖x‖ * B := hi.trans (mul_le_mul_of_nonneg_left hp h.le)
  have ha : B/‖x‖ ≤ 1 := (div_le_one h).mpr hx.le
  rw [heatProj, ite_eq_right hx.not_ge, show x - (B / ‖x‖) • x = (1-B/‖x‖) • x by
    rw [sub_smul, one_smul], real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ h.ne', mul_comm B]
  exact sub_nonpos.mpr h1

theorem heatProj_lipschitz (hB : 0 < B) : LipschitzWith 1 (heatProj B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hx := proj_variation hB (heatProj_bound hB y) x
  have hy := proj_variation hB (heatProj_bound hB x) y
  let d := heatProj B x - heatProj B y
  rw [← neg_sub (heatProj B x) (heatProj B y), inner_neg_right] at hx
  have hl : ‖d‖ ^ 2 ≤ ⟪x-y,d⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    change -⟪x - heatProj B x, d⟫_ℝ ≤ 0 at hx
    change ⟪y - heatProj B y, d⟫_ℝ ≤ 0 at hy
    rw [inner_sub_left] at hx hy
    rw [inner_sub_left]
    linarith only [hx,hy]
  have hh := hl.trans ((le_abs_self _).trans (abs_real_inner_le_norm (x-y) d))
  change ‖d‖ ≤ ‖x-y‖
  nlinarith only [hh, norm_nonneg d, norm_nonneg (x-y)]

theorem heatDrift_lipschitz (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    LipschitzWith 1 (heatDrift B θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (heatProj_lipschitz hB).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, heatDrift, heatDrift,
    add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1,
    Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  linarith only [mul_le_mul_of_nonneg_left h hθ.1]


private theorem proj_center (hB : 0 < B) (hp : ‖p‖ ≤ B)
    (hd : ‖y‖ ≤ ‖x‖) (hh : ‖x - p‖ = ‖y - p‖) :
    ‖heatProj B x-p‖ ≤ ‖heatProj B y-p‖ := by
  rcases le_or_gt ‖y‖ B with hy|hy
  · have h := (heatProj_lipschitz hB).dist_le_mul x p
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show heatProj B p = p by rw [heatProj,ite_eq_left hp], hh] at h
    rwa [show heatProj B y = y by rw [heatProj,ite_eq_left hy]]
  have hx := hy.trans_le hd
  have h0 := hB.trans hy
  have h1 := h0.trans_le hd
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm y p)
  have hj : ⟪y,p⟫_ℝ ≤ ‖y‖ * ‖y‖ :=
    hi.trans (mul_le_mul_of_nonneg_left (hp.trans hy.le) h0.le)
  have hk : 0 ≤ ‖y‖ * (‖x‖+‖y‖) - 2*⟪y,p⟫_ℝ := by
    linarith only [hj, mul_le_mul_of_nonneg_left hd h0.le]
  have hs := congrArg (fun a : ℝ => a^2) hh
  rw [norm_sub_sq_real, norm_sub_sq_real] at hs
  have hv : ⟪y,p⟫_ℝ/‖y‖ ≤ ⟪x,p⟫_ℝ/‖x‖ := by
    rw [div_le_div_iff₀ h0 h1]
    linarith only [mul_nonneg (sub_nonneg.mpr hd) hk, congrArg (fun a : ℝ => ‖y‖*a) hs]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, proj_out hB hx, proj_out hB hy,
    heatProj, heatProj, ite_eq_right hx.not_ge, ite_eq_right hy.not_ge, real_inner_smul_left,
    real_inner_smul_left, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_div_assoc, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hv hB.le]

private theorem proj_residual (hB : 0 < B) (x : V) :
    ‖x-heatProj B x‖ = max (‖x‖ - B) 0 := by
  rcases le_or_gt ‖x‖ B with hx|hx
  · rw [heatProj, ite_eq_left hx, sub_self, norm_zero, max_eq_right (sub_nonpos.mpr hx)]
  have h0 := hB.trans hx
  have ha : B/‖x‖ ≤ 1 := (div_le_one h0).mpr hx.le
  rw [heatProj,ite_eq_right hx.not_ge,max_eq_left (sub_nonneg.mpr hx.le),
    show x - (B / ‖x‖) • x = (1-B/‖x‖) • x by rw [sub_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha), sub_mul, one_mul,
    div_mul_cancel₀ _ h0.ne']

private theorem drift_radius (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1) (x : V) :
    ‖heatDrift B θ x‖ = (1-θ)*‖x‖ + θ*min B ‖x‖ := by
  rcases le_or_gt ‖x‖ B with hx|hx
  · rw [heatDrift, heatProj, ite_eq_left hx, ← add_smul, min_eq_right hx,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    ring
  have h0 := hB.trans hx
  have ha := mul_nonneg hθ.1 (div_pos hB h0).le
  rw [heatDrift, heatProj, ite_eq_right hx.not_ge, smul_smul, ← add_smul, min_eq_left hx.le,
    norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr hθ.2) ha),
    add_mul, mul_assoc θ, div_mul_cancel₀ _ h0.ne']

private theorem drift_dist (B θ : ℝ) (p x : V) :
    ‖heatDrift B θ x - p‖^2 = (1-θ)*‖x-p‖^2 + θ*‖heatProj B x-p‖^2
      - θ*(1-θ)*‖x-heatProj B x‖^2 := by
  rw [heatDrift, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left]
  ring


/-- Increasing the distance from the origin, with distance to a fixed
interior point held constant, reverses the distance inequality to that
point after the drift. -/
theorem heatDrift_distances (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : ‖p‖ ≤ B)
    (hd : ‖y‖ ≤ ‖x‖) (hh : ‖x - p‖ = ‖y - p‖) :
    ‖heatDrift B θ y‖ ≤ ‖heatDrift B θ x‖ ∧
      ‖heatDrift B θ x-p‖ ≤ ‖heatDrift B θ y-p‖ := by
  have hθ' := sub_nonneg.mpr hθ.2
  constructor
  · rw [drift_radius hB hθ, drift_radius hB hθ]
    exact add_le_add (mul_le_mul_of_nonneg_left hd hθ')
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl hd) hθ.1)
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [drift_dist, drift_dist, hh]
    have hr : ‖y-heatProj B y‖ ≤ ‖x-heatProj B x‖ := by
      rw [proj_residual hB, proj_residual hB]
      exact max_le_max (sub_le_sub hd (le_refl B)) le_rfl
    exact sub_le_sub
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (proj_center hB hp hd hh) 2) hθ.1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2)
        (mul_nonneg hθ.1 hθ'))

private theorem sphere_shift (c : ℝ) (e x y : V) :
    ‖x-c • e‖^2 - ‖y-c • e‖^2 =
      (‖x‖^2-‖y‖^2) - 2*c*(⟪x,e⟫_ℝ-⟪y,e⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right]
  ring

private theorem sphere_height (c : ℝ) (e x y : V)
    (hh : ‖x - c • e‖ = ‖y - c • e‖) :
    ‖x‖^2-‖y‖^2 = 2*c*(⟪x,e⟫_ℝ-⟪y,e⟫_ℝ) := by
  have h := sphere_shift c e x y
  rw [hh,sub_self] at h
  exact sub_eq_zero.mp h.symm


private theorem drift_pair_pos (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) (hcB : c ≤ B) (he : ‖e‖ = 1)
    (hh : ‖x - c • e‖ = ‖y - c • e‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) :
    ∃ d ∈ Icc (0:ℝ) c, ‖heatDrift B θ x - d • e‖ = ‖heatDrift B θ y - d • e‖ ∧
      ⟪heatDrift B θ y,e⟫_ℝ ≤ ⟪heatDrift B θ x,e⟫_ℝ := by
  have hp : ‖c • e‖ ≤ B := by
    rwa [norm_smul, he, mul_one, Real.norm_of_nonneg hc.le]
  have hd : ‖y‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply sub_nonneg.mp
    rw [sphere_height c e x y hh]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hz)
  obtain ⟨ha,hb⟩ := heatDrift_distances hB hθ hp hd hh
  let F := fun a : ℝ => ‖heatDrift B θ x - a • e‖ - ‖heatDrift B θ y - a • e‖
  have hF : ContinuousOn F (Icc (0:ℝ) c) := by unfold F; fun_prop
  have h0 : (0:ℝ) ∈ Icc (F c) (F 0) := by
    refine ⟨sub_nonpos.mpr hb,?_⟩
    simpa [F] using (sub_nonneg.mpr ha)
  obtain ⟨d,hc',hd'⟩ := intermediate_value_Icc' hc.le hF h0
  refine ⟨d,hc',sub_eq_zero.mp hd',?_⟩
  have hv := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hw := pow_le_pow_left₀ (norm_nonneg _) ha 2
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*c by positivity)
  linarith only [hv,hw,sphere_shift c e (heatDrift B θ x) (heatDrift B θ y)]

private theorem drift_pair_zero (hB : 0 < B) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hh : ‖x‖ = ‖y‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) :
    ‖heatDrift B θ x‖ = ‖heatDrift B θ y‖ ∧
      ⟪heatDrift B θ y,e⟫_ℝ ≤ ⟪heatDrift B θ x,e⟫_ℝ := by
  have h : ⟪heatProj B y,e⟫_ℝ ≤ ⟪heatProj B x,e⟫_ℝ := by
    unfold heatProj
    rw [hh]
    split
    · exact hz
    · rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  constructor
  · rw [drift_radius hB hθ, drift_radius hB hθ, hh]
  · simp only [heatDrift, inner_add_left, real_inner_smul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left h hθ.1)

/-- The full order is preserved even though a displaced sphere need not
be taken to a sphere. -/
theorem HeatOrdered.drift (hu : HeatOrdered r t e u) (hB : 0 < B)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) B)
    (ht : t ∈ Icc (0 : ℝ) B) (he : ‖e‖ = 1) :
    HeatOrdered r t e (u ∘ heatDrift B θ) := by
  intro c hc x y hh hz
  rcases lt_trichotomy 0 c with h|h|h
  · obtain ⟨d,hd,hp,hq⟩ := drift_pair_pos hB hθ h (hc.2.trans hr.2) he hh hz
    exact hu d ⟨(neg_nonpos.mpr ht.1).trans hd.1,hd.2.trans hc.2⟩ _ _ hp hq
  · subst c
    simp only [zero_smul, sub_zero] at hh
    obtain ⟨hp,hq⟩ := drift_pair_zero hB hθ hh hz
    exact hu 0 hc _ _ (by simpa only [zero_smul, sub_zero] using hp) hq
  · have hb : -c ≤ B := by linarith only [hc.1,ht.2]
    obtain ⟨d,hd,hp,hq⟩ := drift_pair_pos hB hθ (neg_pos.mpr h) hb
      (show ‖-e‖ = 1 by rw [norm_neg,he]) (x := y) (y := x)
      (by simpa only [neg_smul,smul_neg,neg_neg] using hh.symm)
      (by simpa only [inner_neg_right, neg_le_neg_iff] using hz)
    apply hu (-d) ⟨by linarith only [hc.1,hd.2], by linarith only [hr.1,hd.1]⟩
    · simpa only [neg_smul,smul_neg] using hp.symm
    · simpa only [inner_neg_right,neg_le_neg_iff] using hq


/-- Order of the two cones and of the damped projection update. -/
theorem HeatOrdered.clamp (hu : HeatOrdered r t e u) (s : ℝ) :
    HeatOrdered r t e
      (fun x => min ‖x-(-t) • e‖ (max (s-‖x-r • e‖) (u x))) := by
  intro c hc x y hh hz
  have hf := sphere_height c e x y hh
  have h₁ : ‖y-(-t) • e‖ ≤ ‖x-(-t) • e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [sphere_shift (-t) e x y,hf,mul_nonneg (sub_nonneg.mpr hc.1)
      (sub_nonneg.mpr hz)]
  have h₂ : ‖x-r • e‖ ≤ ‖y-r • e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [sphere_shift r e x y,hf,mul_nonneg (sub_nonneg.mpr hc.2)
      (sub_nonneg.mpr hz)]
  exact min_le_min h₁ (max_le_max (sub_le_sub le_rfl h₂) (hu c hc x y hh hz))

theorem HeatOrdered.update (hu : HeatOrdered r t e u) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    HeatOrdered r t e
      (fun x => (u x + a * min ‖x-(-t) • e‖ (max (s-‖x-r • e‖) (u x))) / (1+a)) := by
  intro c hc x y hh hz
  exact div_le_div_of_nonneg_right (add_le_add (hu c hc x y hh hz)
    (mul_le_mul_of_nonneg_left (hu.clamp s c hc x y hh hz) ha)) (by positivity)

open MeasureTheory

private theorem reflected_height {n a : V} (he : 0 ≤ ⟪n, e⟫_ℝ) (ha : 0 ≤ ⟪n, a⟫_ℝ) :
    ⟪(ℝ ∙ n)ᗮ.reflection a,e⟫_ℝ ≤ ⟪a,e⟫_ℝ := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    inner_neg_left, inner_sub_left, two_smul, inner_add_left, real_inner_smul_left]
  have h := mul_nonneg (div_nonneg ha (sq_nonneg ‖n‖)) he
  change -(⟪n,a⟫_ℝ / ‖n‖^2 * ⟪n,e⟫_ℝ +
    ⟪n,a⟫_ℝ / ‖n‖^2 * ⟪n,e⟫_ℝ - ⟪a,e⟫_ℝ) ≤ ⟪a,e⟫_ℝ
  linarith only [h]

private theorem swap_dist (R : V ≃ₗᵢ[ℝ] V) (hx : R x = y) (a : V) :
    ‖y - R a‖ = ‖x-a‖ := by
  rw [← hx, ← map_sub, R.norm_map]

private theorem conv_pair (hu : HeatOrdered r t e u) {k : ℝ → ℝ} (hk : AntitoneOn k (Ici 0))
    (hc : c ∈ Icc (-t) r) (hh : ‖x‖ = ‖y‖) (hz : ⟪y, e⟫_ℝ ≤ ⟪x, e⟫_ℝ) (a : V) :
    let R := (ℝ ∙ (x-y))ᗮ.reflection
    k ‖y-a‖ * u (c • e+a) + k ‖y-R a‖ * u (c • e+R a) ≤
    k ‖x-a‖ * u (c • e+a) + k ‖x-R a‖ * u (c • e+R a) := by
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  have hx : R x = y := Submodule.reflection_sub hh
  have hi : ∀ v, R (R v) = v := Submodule.reflection_reflection _
  have hy : R y = x := by rw [← hx, hi]
  have pos (v : V) (hv : ‖x-v‖ ≤ ‖y-v‖) : u (c • e+R v) ≤ u (c • e+v) := by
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


private theorem double_integral (R : V ≃ₗᵢ[ℝ] V) (p : V)
    (f : V → ℝ) (hf : Integrable f) :
    Integrable (fun a : V => f (p+a) + f (p+R a)) ∧
    (∫ a : V, (f (p+a) + f (p+R a))) = 2 * ∫ a, f a := by
  have hm := (measurePreserving_add_left volume p)
  have hi : Integrable (fun a => f (p+a)) := (hm.integrable_comp hf.1).mpr hf
  have hj : Integrable (fun a => f (p+R a)) :=
    (R.measurePreserving.integrable_comp hi.1).mpr hi
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj, R.measurePreserving.integral_comp
    R.toHomeomorph.measurableEmbedding (fun x => f (p+x)), integral_add_left_eq_self,
    two_mul]

/-- Convolution with any nonincreasing radial kernel preserves all the
displaced-sphere comparisons, provided the defining integrals exist. -/
theorem HeatOrdered.convolution (hu : HeatOrdered r t e u) {k : ℝ → ℝ}
    (hk : AntitoneOn k (Ici 0))
    (hint : ∀ x : V, Integrable (fun a : V => k ‖x-a‖ * u a)) :
    HeatOrdered r t e (fun x => ∫ a : V, k ‖x-a‖ * u a) := by
  intro c hc x y hh hz
  let p := c • e
  let R := (ℝ ∙ ((x-p)-(y-p)))ᗮ.reflection
  let F := fun z a : V => k ‖z-a‖ * u a
  obtain ⟨hi,hxi⟩ := double_integral R p (F x) (hint x)
  obtain ⟨hj,hyi⟩ := double_integral R p (F y) (hint y)
  have hle : (fun a : V => F y (p+a) + F y (p+R a)) ≤
      (fun a : V => F x (p+a) + F x (p+R a)) := by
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

/-- Closure of the order for pointwise convergent sequences. -/
theorem HeatOrdered.limit {v : ℕ → V → ℝ} (hv : ∀ n, HeatOrdered r t e (v n))
    (hl : ∀ x, Filter.Tendsto (fun n => v n x) Filter.atTop (nhds (u x))) :
    HeatOrdered r t e u := by
  intro c hc x y hh hz
  exact le_of_tendsto_of_tendsto' (hl y) (hl x) (fun n => hv n c hc x y hh hz)

end Neumann
