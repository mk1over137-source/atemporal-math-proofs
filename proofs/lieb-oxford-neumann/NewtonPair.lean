module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import NewtonControl
public import RealGreen

@[expose] public section

/-! The classical Neumann dipole as an almost everywhere differentiable flux
field with an integrable pointwise slope, boundary tangency and specified divergence. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B h : ℝ} {c v w x : V₃}

section Linear
variable {F G : V₃ → V₃} {M N : ℝ} {f g : V₃ → ℝ}

private lemma field_add (hf : Controlled B F M f) (hg : Controlled B G N g) :
    Controlled B (fun x => F x + G x) (M+N) (fun x => f x + g x) := by
  refine ⟨add_nonneg hf.pos hg.pos,
    fun x hx => (norm_add_le ..).trans (add_le_add (hf.bdd x hx) (hg.bdd x hx)),
    hf.meas.add hg.meas, hf.ig.add hg.ig, ?_, ?_⟩
  · filter_upwards [hf.lip,hg.lip] with x hfx hgx
    refine ⟨add_nonneg hfx.1 hgx.1, fun y hy => ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hfx.2 _ hy) (hgx.2 _ hy))
  · filter_upwards [hf.diff,hg.diff] with x hfx hgx
    exact hfx.add hgx

private lemma field_sub (hf : Controlled B F M f) (hg : Controlled B G N g) :
    Controlled B (fun x => F x - G x) (M+N) (fun x => f x + g x) := by
  refine ⟨add_nonneg hf.pos hg.pos,
    fun x hx => (norm_sub_le ..).trans (add_le_add (hf.bdd x hx) (hg.bdd x hx)),
    hf.meas.sub hg.meas, hf.ig.add hg.ig, ?_, ?_⟩
  · filter_upwards [hf.lip,hg.lip] with x hfx hgx
    refine ⟨add_nonneg hfx.1 hgx.1, fun y hy => ?_⟩
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le ..).trans (add_le_add (hfx.2 _ hy) (hgx.2 _ hy))
  · filter_upwards [hf.diff,hg.diff] with x hfx hgx
    exact hfx.sub hgx

private lemma div_add (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    fluxDiv (fun y => F y + G y) x = fluxDiv F x + fluxDiv G x := by
  unfold fluxDiv
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  simp only [add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma div_sub (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    fluxDiv (fun y => F y - G y) x = fluxDiv F x - fluxDiv G x := by
  unfold fluxDiv
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]

end Linear

/-- Truncated field of one pole with its regular boundary correction. -/
def singleField (B h : ℝ) (c x : V₃) : V₃ :=
  newtField h c x + gradient (fun y => regKernel B y c) x

theorem singleField_gradient (hh : 0 < h) (hc : ‖c‖ < B) (hx : ‖x‖ ≤ B)
    (hne : x ≠ c) (hr : ‖x-c‖ ≠ h) :
    HasGradientAt (smearedPotential B h c) (singleField B h c x) x := by
  have hs := newtField_gradient hh hne hr
  have hk := ((regKernel_harmonic hc hx).1.differentiableAt (by norm_num)).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, singleField, map_add]
  exact hs.hasFDerivAt.fun_add hk.hasFDerivAt

theorem singleField_spec (hh : 0 < h) (hc : ‖c‖ < B) :
    (∃ M g, Controlled B (singleField B h c) M g) ∧
    (∀ᵐ x ∂volume.restrict (ball 0 B), gradient (smearedPotential B h c) x = singleField B h c x) ∧
    (∀ᵐ x ∂volume.restrict (ball 0 B), fluxDiv (singleField B h c) x = -rho h c x) := by
  obtain ⟨_, _, hf⟩ := newtField_controlled c hh ((norm_nonneg c).trans_lt hc)
  obtain ⟨_, _, hg⟩ := regKernel_controlled hc
  refine ⟨⟨_, _, field_add hf hg⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (newtField_ae_regular c h)] with x hx he
    exact (singleField_gradient hh hc (mem_ball_zero_iff.mp hx).le he.1 he.2).gradient
  · filter_upwards [ae_restrict_mem measurableSet_ball, hf.diff, hg.diff,
      ae_restrict_of_ae (newtField_flux c hh)] with x hx hfx hgx hdiv
    change fluxDiv (fun y => newtField h c y + gradient (fun z => regKernel B z c) y) x = _
    rw [div_add hfx hgx, hdiv]
    exact add_eq_left.mpr (regKernel_div hc (mem_ball_zero_iff.mp hx).le)

theorem smeared_lipschitz (hh : 0 < h) (hc : ‖c‖ < B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (smearedPotential B h c) (closedBall 0 B) := by
  have h₁ : LipschitzOnWith ⟨1/h^2, by positivity⟩ (fun x => shellNewton h ‖x-c‖)
      (closedBall 0 B) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    have hl := shellNewton_scaled_lipschitz hh (norm_nonneg (x-c)) (norm_nonneg (y-c))
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)] at hl
    have h₂ := abs_norm_sub_norm_le (x-c) (y-c)
    rw [sub_sub_sub_cancel_right] at h₂
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ 1/h^2 * ‖x-y‖
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    exact hl.trans h₂
  have hr : ContDiffOn ℝ 2 (fun x => regKernel B x c) (closedBall 0 B) :=
    fun x hx => (regKernel_harmonic hc (mem_closedBall_zero_iff.mp hx)).1.contDiffWithinAt
  obtain ⟨K,hK⟩ := hr.exists_lipschitzOnWith (by norm_num) (convex_closedBall ..)
    (isCompact_closedBall ..)
  exact ⟨_, h₁.add hK⟩

/-- Corrected field of the positive pole v and negative pole w. -/
def dipoleField (B h : ℝ) (v w x : V₃) := singleField B h v x - singleField B h w x

theorem dipole_gradient (hh : 0 < h) (hv : ‖v‖ < B) (hw : ‖w‖ < B) (hx : ‖x‖ ≤ B)
    (hne : x ≠ v ∧ ‖x-v‖ ≠ h) (hne' : x ≠ w ∧ ‖x-w‖ ≠ h) :
    HasGradientAt (dipole B h v w) (dipoleField B h v w x) x := by
  have hs := singleField_gradient hh hv hx hne.1 hne.2
  have ht := singleField_gradient hh hw hx hne'.1 hne'.2
  rw [hasGradientAt_iff_hasFDerivAt, dipoleField, map_sub]
  exact hs.hasFDerivAt.fun_sub ht.hasFDerivAt

theorem dipole_normal (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hx : ‖x‖ = B) : ⟪x,dipoleField B h v w x⟫_ℝ = 0 := by
  have hB : 0 < B := by linarith [norm_nonneg v]
  have hne (c : V₃) (hc : ‖c‖+h < B) : x ≠ c ∧ ‖x-c‖ ≠ h := by
    have h : h < ‖x-c‖ := by linarith [norm_sub_norm_le x c]
    exact ⟨fun he => by simp [he, not_lt.mpr hh.le] at h, h.ne'⟩
  have hg := dipole_gradient hh (by linarith : ‖v‖ < B) (by linarith : ‖w‖ < B) hx.le
    (hne v hv) (hne w hw)
  let ω := B⁻¹ • x
  have hω : ‖ω‖ = 1 := by
    rw [show ω = B⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity), hx,
      inv_mul_cancel₀ hB.ne']
  have he : B • ω = x := smul_inv_smul₀ hB.ne' x
  have hd : HasDerivAt (fun t : ℝ => t • ω) ω B := by
    simpa using (hasDerivAt_id' B).smul_const ω
  have hD : HasFDerivAt (dipole B h v w)
      (InnerProductSpace.toDual ℝ V₃ (dipoleField B h v w x)) ((fun t : ℝ => t • ω) B) := by
    dsimp only
    rw [he]
    exact hg.hasFDerivAt
  have hDA : HasDerivAt ((dipole B h v w) ∘ (fun t : ℝ => t • ω)) 0 B :=
    smearedPair_hasDerivAt hω hh hh hv hw
  have hz := (HasFDerivAt.comp_hasDerivAt (l := dipole B h v w)
    (f := fun t : ℝ => t • ω) B hD hd).unique hDA
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hz
  calc
    _ = ⟪B • ω,dipoleField B h v w x⟫_ℝ := by rw [he]
    _ = 0 := by rw [real_inner_smul_left, hz, mul_zero]

theorem dipole_field_spec (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B) :
    (∃ K : ℝ≥0, LipschitzOnWith K (dipole B h v w) (closedBall 0 B)) ∧
    ∃ (W : V₃ → V₃), ∃ M g, Controlled B W M g ∧
      (∀ x, ‖x‖ = B → ⟪x,W x⟫_ℝ = 0) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 B), gradient (dipole B h v w) x = W x) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 B), fluxDiv W x = rho h w x - rho h v x) := by
  have hv' : ‖v‖ < B := by linarith
  have hw' : ‖w‖ < B := by linarith
  obtain ⟨_,hl⟩ := smeared_lipschitz hh hv'
  obtain ⟨_,hr⟩ := smeared_lipschitz hh hw'
  obtain ⟨⟨_,_,hf⟩, _, h₁⟩ := singleField_spec hh hv'
  obtain ⟨⟨_,_,hg⟩, _, h₂⟩ := singleField_spec hh hw'
  refine ⟨⟨_,hl.sub hr⟩, dipoleField B h v w, _, _, field_sub hf hg,
    fun _ hx => dipole_normal hh hv hw hx, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (newtField_ae_regular v h),
      ae_restrict_of_ae (newtField_ae_regular w h)] with x hx he he'
    exact (dipole_gradient hh hv' hw' (mem_ball_zero_iff.mp hx).le he he').gradient
  · filter_upwards [h₁, h₂, hf.diff, hg.diff] with x hfx hgx hfd hgd
    exact (div_sub hfd hgd).trans (by rw [hfx,hgx]; ring)

end Neumann
