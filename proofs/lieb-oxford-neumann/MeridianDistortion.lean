module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianLift
public import PlateGrowth

@[expose] public section

/-!
# Uniform distortion under a small translation

The radial cutoff has slope at most one over the width. The Jacobian
differs from one by at most the relative step and the inverse differential
has norm at most one plus twice this quantity. These estimates require no
field equations and are uniform over all finite Lipschitz constants.
-/

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ c σ τ : ℝ} {e v x : V} {f : V → ℝ}
namespace MeridianData
variable (D : MeridianData B r t δ)

theorem invSlide_bound (he : ‖e‖ = 1) (hv : 0 < ‖v‖) (β : ℝ) :
    ‖invSlide v e β‖ ≤ 1 + |β| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h : |normalForm v y| ≤ ‖y‖ := by
    rw [normalForm_apply,abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm]
    exact abs_real_inner_le_norm v y
  rw [invSlide_apply,add_mul,one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) _

private theorem jacobian_bound {w : ℝ} (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hw : |w| ≤ 1) :
    0 < axialJac (-σ/D.width) τ w ∧
    |axialJac (-σ/D.width) τ w| ≤ 1+|τ|/D.width ∧
    |τ*(-σ/D.width)/axialJac (-σ/D.width) τ w| ≤ 2*(|τ|/D.width) := by
  let a := τ * (-σ/D.width)
  let ε := |τ|/D.width
  have hD := D.width_pos
  have ha : |a| = ε := by
    unfold a ε
    rw [abs_mul,abs_div,abs_neg,hs,abs_of_pos hD]
    ring
  have hp : 0 ≤ ε := ha ▸ abs_nonneg a
  have hε : ε ≤ 1/2 := (div_le_iff₀ hD).mpr (by linarith)
  have hw' : |a*w| ≤ ε := by
    rw [abs_mul,ha]
    exact mul_le_of_le_one_right hp hw
  have hl : 1/2 ≤ 1 + a*w := by linarith [(abs_le.mp hw').1]
  have hj : 0 < 1 + a*w := by linarith
  rw [axialJac,← mul_assoc τ]
  refine ⟨hj,?_,?_⟩
  · rw [abs_of_pos hj]
    exact add_le_add_right (abs_le.mp hw').2 _
  · change |a / (1 + a*w)| ≤ 2*ε
    rw [abs_div,ha,abs_of_pos hj,div_le_iff₀ hj]
    nlinarith only [mul_le_mul_of_nonneg_left hl hp]

private theorem differential_bound (he : ‖e‖ = 1) (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hf : DifferentiableAt ℝ f x)
    (ha : ‖x-c • e‖ ≠ δ+D.width) (hb : ‖x-c • e‖ ≠ δ+2*D.width) :
    |(fderiv ℝ (D.transport e c σ τ) x).det| ≤ 1+|τ|/D.width ∧
    ‖fderiv ℝ (D.moved e c σ τ f) (D.transport e c σ τ x)‖ ≤
      (1+2*(|τ|/D.width))*‖fderiv ℝ f x‖ := by
  by_cases hx : x ∈ D.annulus e c
  · have hi : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width) :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm ha),lt_of_le_of_ne hx.2 hb⟩
    have hv : ‖x-c • e‖ ∈ D.radii := hx
    have hw : |⟪x-c • e,e⟫_ℝ/‖x-c • e‖| ≤ 1 :=
      abs_le.mpr (D.coords_band he hv).2
    obtain ⟨hJ,hJ',hk⟩ := D.jacobian_bound hs ht hw
    obtain ⟨hd,hd'⟩ := D.transport_jac e c σ τ x hi
    have hM := D.invSlide_left (σ := σ) (τ := τ) (e := e) (x := x) (c := c) hi hJ.ne'
    rw [hd',D.moved_differential he hs ht hf hd hM]
    refine ⟨hJ', (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_⟩
    rw [mul_comm ‖fderiv ℝ f x‖]
    exact mul_le_mul_of_nonneg_right ((invSlide_bound he (D.radius_bounds hv).1 _).trans
      (add_le_add_right hk _)) (norm_nonneg _)
  · have h := D.transport_flat e c σ τ x (by
      change ¬ (δ+D.width ≤ ‖x-c • e‖ ∧ ‖x-c • e‖ ≤ δ+2*D.width) at hx
      exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge fun h'' => hx ⟨le_of_not_gt h',h''⟩)
    have hM : Function.LeftInverse (ContinuousLinearMap.id ℝ V)
        (fderiv ℝ (D.transport e c σ τ) x) := by rw [h.fderiv]; exact fun _ => rfl
    have hid : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
    rw [D.moved_differential he hs ht hf h.differentiableAt hM,h.fderiv,hid,abs_one]
    have hε := div_nonneg (abs_nonneg τ) D.width_pos.le
    refine ⟨le_add_of_nonneg_right hε,?_⟩
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

/-- An admissible displacement controls the penalized energy uniformly
over all globally Lipschitz competitors. -/
theorem score_distortion (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) (hs : |σ| = 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |τ| ≤ D.width/2 → ∀ (K : ℝ≥0) (f : V → ℝ),
      LipschitzWith K f →
      plateScore n B (D.moved e c σ τ f) ≤ (1+C*|τ|)*plateScore n B f := by
  have hw := D.width_pos
  refine ⟨32*((n:ℝ)+2)/D.width,by positivity,?_⟩
  intro τ ht K f hf
  have hg : LipschitzWith (K*2) (D.moved e c σ τ f) :=
    hf.comp (D.transport_inv_lip he hs ht c)
  obtain ⟨hi,heq⟩ := D.transport_integral he hc hs ht (D.diff_off_seams e c σ τ)
    (plateDensity_int hg B n)
  have hε := div_nonneg (abs_nonneg τ) hw.le
  have hε' : |τ|/D.width ≤ 1/2 := (div_le_iff₀ hw).mpr (by linarith)
  rw [plateScore_int hg,plateScore_int hf,heq,
    show 32*((n:ℝ)+2)/D.width*|τ| = 32*((n:ℝ)+2)*(|τ|/D.width) by ring,
    mul_left_comm (1+_) (3/(2*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_ae hi (Integrable.const_mul (plateDensity_int hf B n) _) ?_
  apply ae_restrict_of_ae
  filter_upwards [hf.ae_differentiableAt (μ := volume),off_sphere (c • e) (δ+D.width),
    off_sphere (c • e) (δ+2*D.width)] with x hd ha hb
  obtain ⟨hj,hp⟩ := D.differential_bound he hs ht hd ha hb
  exact plateLaw_distortion n (norm_nonneg _) (norm_nonneg _) hε hε' hj hp

end MeridianData
end Neumann
