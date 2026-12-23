module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateLaw
public import MeridianJac
public import AxialIntegral
public import MeridianChange

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ
variable {B b s δ r t c σ τ : ℝ} {e v x : V} {f : V → ℝ} {n : ℕ} {K : ℝ≥0}

namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Radius of v and its polar cosine relative to a unit axis e. -/
def coords (v e : V) : H := (‖v‖, ⟪v,e⟫_ℝ / ‖v‖)

/-- Closed transition shell about the point at height c on the axis e. -/
def annulus (e : V) (c : ℝ) : Set V := {x | ‖x-c • e‖ ∈ D.radii}

theorem annulus_measurable (e : V) (c : ℝ) : MeasurableSet (D.annulus e c) :=
  (continuous_id'.sub continuous_const).norm.measurable measurableSet_Icc

theorem annulus_subset (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) :
    D.annulus e c ⊆ ball (0:V) B := by
  intro y hy
  have hb := D.radius_bounds (R := ‖y-c • e‖) hy
  have hu := norm_add_le (y-c • e) (c • e)
  rw [sub_add_cancel,norm_smul,he,mul_one] at hu
  apply mem_ball_zero_iff.mpr
  rcases hc with h|h <;> subst c
  · rw [Real.norm_of_nonneg D.hr] at hu
    linarith [hb.2.2.1]
  · rw [norm_neg,Real.norm_of_nonneg D.ht] at hu
    linarith [hb.2.2.2.1]

theorem coords_band (he : ‖e‖ = 1) (hv : ‖v‖ ∈ D.radii) :
    coords v e ∈ D.band := by
  refine ⟨hv,abs_le.mp ?_⟩
  change |⟪v,e⟫_ℝ / ‖v‖| ≤ 1
  rw [abs_div,abs_of_pos (D.radius_bounds hv).1,div_le_iff₀ (D.radius_bounds hv).1,one_mul]
  simpa [he] using abs_real_inner_le_norm v e


theorem sweep_unit (c : ℝ) {p : H} (hp : p ∈ D.band) :
    ((sweep c p).1 / p.1)^2 + p.2^2 = 1 := by
  have hr := (D.radius_bounds hp.1).1
  have hz : c + p.1 * p.2 ∈ Icc (c-p.1) (c+p.1) :=
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hp.2.1 hr.le],
     by nlinarith [mul_le_mul_of_nonneg_left hp.2.2 hr.le]⟩
  have h : (sweep c p).1^2 + (c+p.1*p.2-c)^2 = p.1^2 := meridianArc_sq hz
  field_simp
  nlinarith only [h]

/-- Pointwise information on the undeformed solution only. The last
identity resolves the derivative in the radial direction about each
plate into its cylindrical and axial components. -/
structure Slice (L : D.Mechanics) (n : ℕ) (e : V) (f : V → ℝ) : Prop where
  law : ∀ p : H, L.G p = plateLaw n (Real.sqrt (p.1^2+p.2^2))
  components : ∀ c, c = r ∨ c = -t → ∀ x ∈ D.annulus e c,
    let p := coords (x-c • e) e
    let a := D.sliceGrad c p
    let A := fderiv ℝ f x
    ‖A‖^2 = a.1^2+a.2^2 ∧ A e = a.2 ∧
    A (x-c • e) / ‖x-c • e‖ = ((sweep c p).1 / p.1)*a.1 + p.2*a.2

/-- Energy change with the slide Jacobian included, before radial integration. -/
def localChange (L : D.Mechanics) (c κ τ : ℝ) (p : H) : ℝ :=
  axialJac κ τ p.2 * L.G (D.pullGrad c κ τ p) - L.G (D.sliceGrad c p)


theorem localChange_continuous (L : D.Mechanics) (hc : c = r ∨ c = -t)
    {κ : ℝ} (hj : ∀ p ∈ D.band, 0 < axialJac κ τ p.2) :
    ContinuousOn (D.localChange L c κ τ) D.band := by
  have hw := (D.density_continuous L hc (I := {τ}) (κ := κ)
    (by rintro ⟨a,p⟩ ⟨ha,hp⟩; change a = τ at ha; subst a; exact (hj p hp).ne')).1
  have h : ContinuousOn (D.workDensity L c κ τ) D.band :=
    hw.comp' (continuous_const.prodMk continuous_id').continuousOn
      (fun _ hp => ⟨rfl,hp⟩)
  refine (h.div₀ (continuous_fst.pow 2).continuousOn
    (fun _ hp => pow_ne_zero _ (D.radius_bounds hp.1).1.ne')).congr ?_
  intro p hp
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (D.radius_bounds hp.1).1.ne')).symm

theorem diff_off_seams (e : V) (c σ τ : ℝ) (x : V) (h₁ : ‖x-c • e‖ ≠ δ+D.width)
    (h₂ : ‖x-c • e‖ ≠ δ+2*D.width) : DifferentiableAt ℝ (D.transport e c σ τ) x := by
  rcases lt_or_gt_of_ne h₁ with h|h
  · exact (D.transport_flat e c σ τ x (.inl h)).differentiableAt
  rcases lt_or_gt_of_ne h₂ with k|k
  · exact (D.transport_jac e c σ τ x ⟨h,k⟩).1
  · exact (D.transport_flat e c σ τ x (.inr k)).differentiableAt

end MeridianData
end Neumann
