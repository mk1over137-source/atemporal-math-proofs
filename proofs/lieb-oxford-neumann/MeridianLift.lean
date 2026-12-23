module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianSlice
public import MeridianNorm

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

/-- Change in plate energy density after transport, including the Jacobian factor. -/
def densityChange (e : V) (c σ τ : ℝ) (f : V → ℝ) (n : ℕ) (x : V) :=
  |(fderiv ℝ (D.transport e c σ τ) x).det| *
    plateDensity n (D.moved e c σ τ f) (D.transport e c σ τ x) - plateDensity n f x

theorem densityChange_flat (he : ‖e‖ = 1) (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hf : DifferentiableAt ℝ f x) (hx : x ∉ D.annulus e c) (n : ℕ) :
    D.densityChange e c σ τ f n x = 0 := by
  have h := D.transport_flat e c σ τ x (by
    change ¬ (δ+D.width ≤ ‖x-c • e‖ ∧ ‖x-c • e‖ ≤ δ+2*D.width) at hx
    exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge fun h'' => hx ⟨le_of_not_gt h',h''⟩)
  have hM : Function.LeftInverse (ContinuousLinearMap.id ℝ V)
      (fderiv ℝ (D.transport e c σ τ) x) := by rw [h.fderiv]; exact fun _ => rfl
  have hid : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
  unfold densityChange plateDensity
  rw [D.moved_differential he hs ht hf h.differentiableAt hM,h.fderiv,hid,abs_one,
      one_mul,sub_eq_zero]
  rfl

theorem densityChange_shell {L : D.Mechanics} (Hf : D.Slice L n e f)
    (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hj : ∀ p ∈ D.band, 0 < axialJac (-σ/D.width) τ p.2)
    (hf : DifferentiableAt ℝ f x)
    (hx : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width)) :
    D.densityChange e c σ τ f n x = D.localChange L c (-σ/D.width) τ (coords (x-c • e) e) := by
  let v := x-c • e
  let p := coords v e
  have hv : ‖v‖ ∈ D.radii := Ioo_subset_Icc_self hx
  have hv' : v ≠ 0 := norm_pos_iff.mp (D.radius_bounds hv).1
  have hp := D.coords_band he hv
  have hJ := hj p hp
  obtain ⟨hd,hd'⟩ := D.transport_jac e c σ τ x hx
  have hM := D.invSlide_left (σ := σ) (τ := τ) (e := e) (x := x) (c := c) hx hJ.ne'
  obtain ⟨h₁,h₂,h₃⟩ := Hf.components c hc x hv
  let k := -σ/D.width
  let A := fderiv ℝ f x
  have hm : ‖fderiv ℝ (D.moved e c σ τ f) (D.transport e c σ τ x)‖^2 =
      (D.pullGrad c k τ p).1^2 + (D.pullGrad c k τ p).2^2 := by
    rw [D.moved_differential he hs ht hf hd hM]
    exact invSlide_norm (v := v) (A := A) (e := e) hv' h₁ h₂ h₃ (D.sweep_unit c hp)
      (τ*k / axialJac k τ p.2)
  unfold densityChange plateDensity localChange
  change 0 < axialJac (-σ / D.width) τ (⟪x-c • e,e⟫_ℝ / ‖x-c • e‖) at hJ
  unfold k p v at hm
  rw [hd',abs_of_pos hJ,Hf.law,Hf.law,← hm,← h₁,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl


theorem densityChange_integral {L : D.Mechanics} (Hf : D.Slice L n e f)
    (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hj : ∀ p ∈ D.band, 0 < axialJac (-σ/D.width) τ p.2) (hf : LipschitzWith K f) :
    (∫ x in ball (0:V) B, D.densityChange e c σ τ f n x) =
      2*Real.pi * ∫ p in D.band, D.workDensity L c (-σ/D.width) τ p := by
  let F := D.localChange L c (-σ/D.width) τ
  have hF : ContinuousOn F D.band := D.localChange_continuous L hc hj
  have h₀ : 0 < δ + D.width := add_pos D.hδ D.width_pos
  have h₁ : δ+D.width ≤ δ+2*D.width := by linarith [D.width_pos]
  have hA := D.annulus_measurable e c
  have h : (∫ x in ball (0:V) B, D.densityChange e c σ τ f n x) =
      ∫ x in ball (0:V) B, (D.annulus e c).indicator (fun z => F (coords (z-c • e) e)) x := by
    apply setIntegral_congr_ae measurableSet_ball
    filter_upwards [hf.ae_differentiableAt (μ := volume),off_sphere (c • e) (δ+D.width),
      off_sphere (c • e) (δ+2*D.width)] with x hd ha hb _
    by_cases hx : x ∈ D.annulus e c
    · rw [indicator_of_mem hx]
      exact D.densityChange_shell Hf he hc hs ht hj hd
        ⟨lt_of_le_of_ne hx.1 (Ne.symm ha),lt_of_le_of_ne hx.2 hb⟩
    · rw [indicator_of_notMem hx]
      exact D.densityChange_flat he hs ht hd hx n
  rw [h,setIntegral_indicator hA,inter_eq_self_of_subset_right (D.annulus_subset he hc)]
  exact axial_band_integral h₀ h₁ he (c • e) hF

/-- Exact energy identity for the three-dimensional pullback. No
perturbed minimizer, comparison estimate or derivative is an input. -/
theorem moved_score {L : D.Mechanics} (Hf : D.Slice L n e f)
    (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) (hs : |σ| = 1) (hf : LipschitzWith K f) :
    ∀ᶠ τ in 𝓝 (0:ℝ), plateScore n B (D.moved e c σ τ f) =
      plateScore n B f + D.work L c σ τ := by
  obtain ⟨a,ha,hj⟩ := D.jacobian_window (-σ/D.width)
  have hw := half_pos D.width_pos
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr ha) ha,
    Icc_mem_nhds (neg_lt_zero.mpr hw) hw] with τ hτ ht
  have ht' : |τ| ≤ D.width/2 := abs_le.mpr ht
  have hJ : ∀ p ∈ D.band, 0 < axialJac (-σ/D.width) τ p.2 :=
    fun p hp => hj (τ,p) ⟨hτ,hp⟩
  have hg : LipschitzWith (K*2) (D.moved e c σ τ f) :=
    hf.comp (D.transport_inv_lip he hs ht' c)
  obtain ⟨hi,heq⟩ := D.transport_integral he hc hs ht' (D.diff_off_seams e c σ τ)
    (plateDensity_int hg B n)
  have hh := D.densityChange_integral Hf he hc hs ht' hJ hf
  unfold densityChange at hh
  rw [integral_sub hi (plateDensity_int hf B n),← heq] at hh
  rw [plateScore_int hg,plateScore_int hf,sub_eq_iff_eq_add.mp hh,work]
  field_simp
  ring

theorem moved_score_deriv {L : D.Mechanics} (Hf : D.Slice L n e f)
    (he : ‖e‖ = 1) (hc : c = r ∨ c = -t) (hs : |σ| = 1) (hf : LipschitzWith K f) :
    HasDerivAt (fun τ => plateScore n B (D.moved e c σ τ f)) (3*σ*D.traction c) 0 :=
  ((D.work_deriv L hc σ).const_add (plateScore n B f)).congr_of_eventuallyEq
    (D.moved_score Hf he hc hs hf)

end MeridianData
end Neumann
