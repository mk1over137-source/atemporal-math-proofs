-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedFluxDipole

@[expose] public section

/-! # The regularized dipole and its exterior gradient -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {δ : ℝ} {p e x : Space n}

/-- A locally Lipschitz field agreeing with the dipole gradient outside
the regularizing ball. The formula inside that ball is an extension. -/
def dipoleField (δ : ℝ) (p e x : Space n) : Space n :=
  ((max δ ‖x - p‖) ^ n)⁻¹ • e -
    ((n : ℝ) * ⟪x - p, e⟫_ℝ / (max δ ‖x - p‖) ^ (n + 2)) • (x - p)

private theorem dipole_local {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space n × ℝ → F} (hδ : 0 < δ)
    (hf : ∀ y, 0 < y.2 → ContDiffAt ℝ 1 f y) (p : Space n) :
    LocallyLipschitz (fun x => f (x - p, max δ ‖x - p‖)) := by
  let g := fun x : Space n => (x - p, max δ ‖x - p‖)
  have h₁ : LipschitzWith 1 (fun x : Space n => x - p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_right, NNReal.coe_one, one_mul]
  have h₂ : LipschitzWith 1 (fun x : Space n => max δ ‖x - p‖) := by
    simpa only [dist_eq_norm] using (LipschitzWith.dist_left p).const_max δ
  have hg : LipschitzWith 1 g := by simpa only [max_self] using h₁.prodMk h₂
  intro x
  obtain ⟨K, s, hs, hK⟩ := (hf (g x) (lt_of_lt_of_le hδ (le_max_left ..))).exists_lipschitzOnWith
  exact ⟨_, g ⁻¹' s, hg.continuous.continuousAt hs, hK.comp hg.lipschitzOnWith (fun _ h => h)⟩

/-- The direction factor and radial denominator remain regular across the cutoff. -/
theorem dipole_locallyLipschitz (hδ : 0 < δ) (p e : Space n) :
    LocallyLipschitz (dipole δ p e) := by
  apply dipole_local (f := fun y => ⟪y.1, e⟫_ℝ / y.2 ^ n) hδ _ p
  intro y hy
  exact (contDiffAt_fst.inner ℝ contDiffAt_const).fun_div (by fun_prop) (pow_pos hy _).ne'

/-- The cutoff also makes the extended field locally Lipschitz. -/
theorem dipoleField_locallyLipschitz (hδ : 0 < δ) (p e : Space n) :
    LocallyLipschitz (dipoleField δ p e) := by
  apply dipole_local (f := fun y => (y.2 ^ n)⁻¹ • e -
    ((n : ℝ) * ⟪y.1, e⟫_ℝ / y.2 ^ (n + 2)) • y.1) hδ _ p
  intro y hy
  have h : ContDiffAt ℝ 1 (fun z : Space n × ℝ => (z.2 ^ n)⁻¹) y :=
    ContDiffAt.inv (by fun_prop) (pow_pos hy _).ne'
  have h' : ContDiffAt ℝ 1 (fun z : Space n × ℝ =>
      (n : ℝ) * ⟪z.1, e⟫_ℝ / z.2 ^ (n + 2)) y :=
    (contDiffAt_const.mul (contDiffAt_fst.inner ℝ contDiffAt_const)).fun_div
      (by fun_prop) (pow_pos hy _).ne'
  exact (h.fun_smul contDiffAt_const).sub (h'.fun_smul contDiffAt_fst)

/-- An ambient Lipschitz representative with the prescribed values and
derivatives on an arbitrary ball. -/
theorem dipole_extension (hδ : 0 < δ) (p e : Space n) (B : ℝ) :
    ∃ (K : ℝ≥0) (g : Space n → ℝ), LipschitzWith K g ∧
      EqOn (dipole δ p e) g (closedBall 0 B) ∧
      EqOn (fderiv ℝ (dipole δ p e)) (fderiv ℝ g) (ball 0 B) := by
  obtain ⟨K, hK⟩ := (dipole_locallyLipschitz hδ p e).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : Space n) B)
  obtain ⟨g, hg, he⟩ := hK.extend_real
  refine ⟨K, g, hg, he, ?_⟩
  exact fun x hx => (he.eventuallyEq.filter_mono
    (le_principal_iff.mpr (closedBall_mem_nhds_of_mem hx))).fderiv_eq

private theorem shifted_dir (x p v : Space n) :
    HasDerivAt (fun t : ℝ => x + t • v - p) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).sub_const p

/-- The interior regularization is affine. -/
theorem dipole_inner (hx : ‖x - p‖ < δ) (e v : Space n) :
    fderiv ℝ (dipole δ p e) x v = ⟪(δ ^ n)⁻¹ • e, v⟫_ℝ := by
  let f := fun z : Space n => ⟪z - p, e⟫_ℝ / δ ^ n
  have h : dipole δ p e =ᶠ[𝓝 x] f := by
    have hc : Continuous (fun z : Space n => ‖z - p‖) := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hx)] with z hz
    rw [dipole, max_eq_left (le_of_lt hz)]
  have hs : ContDiffAt ℝ 1 (fun z : Space n => z - p) x := by fun_prop
  have hc : ContDiffAt ℝ 1 f x := (hs.inner ℝ contDiffAt_const).fun_div
    contDiffAt_const (pow_pos ((norm_nonneg _).trans_lt hx) n).ne'
  have hd := hc.differentiableAt one_ne_zero
  have hv := ((shifted_dir x p v).inner ℝ (hasDerivAt_const _ e)).div_const (δ ^ n)
  rw [h.fderiv_eq]
  refine ((hd.hasFDerivAt.hasLineDerivAt v).unique hv).trans ?_
  simp only [inner_zero_right, zero_add, real_inner_smul_left, div_eq_mul_inv,
    real_inner_comm e v, mul_comm]

/-- The field represents the classical derivative on the exterior. -/
theorem dipole_outer (hδ : 0 < δ) (hx : δ < ‖x - p‖) (e v : Space n) :
    fderiv ℝ (dipole δ p e) x v = ⟪dipoleField δ p e x, v⟫_ℝ := by
  let f := fun z : Space n => ⟪z - p, e⟫_ℝ / ‖z - p‖ ^ n
  have hp := hδ.trans hx
  have h : dipole δ p e =ᶠ[𝓝 x] f := by
    have hc : Continuous (fun z : Space n => ‖z - p‖) := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hx)] with z hz
    rw [dipole, max_eq_right (le_of_lt hz)]
  have hs : ContDiffAt ℝ 1 (fun z : Space n => z - p) x := by fun_prop
  have hc : ContDiffAt ℝ 1 f x := (hs.inner ℝ contDiffAt_const).fun_div
    ((hs.norm ℝ (norm_pos_iff.mp hp)).pow n) (pow_pos hp n).ne'
  have hd := hc.differentiableAt one_ne_zero
  have hu := shifted_dir x p v
  have hv := flux_quotient_deriv (hu.inner ℝ (hasDerivAt_const _ e)) hu (by simpa using hp)
  rw [h.fderiv_eq]
  refine ((hd.hasFDerivAt.hasLineDerivAt v).unique hv).trans ?_
  simp only [dipoleField, zero_smul, add_zero, inner_zero_right, zero_add, max_eq_right hx.le,
    inner_sub_left, real_inner_smul_left, real_inner_comm e v, pow_add]
  field_simp

end Weighted
