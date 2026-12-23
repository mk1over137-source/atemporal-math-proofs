-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Differentiating a rotation of the spherical integral

Orthogonal maps preserve the sphere measure by preserving the volumes of
the corresponding cones. Two reflections give a path starting at the identity.
Its velocity generates a tangential derivative with zero spherical integral.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace Pointwise NNReal

variable {n : ℕ} {R : ℝ} {v e : Space n}

/-- Orthogonal maps preserve spherical integrals, with the measure induced by volume. -/
theorem sphere_integral_isometry (Q : Space n ≃ₗᵢ[ℝ] Space n) (R : ℝ) (f : Space n → ℝ) :
    (∫ w : sphere (0 : Space n) 1, f (Q (R • (w : Space n))) ∂volume.toSphere) =
      ∫ w : sphere (0 : Space n) 1, f (R • (w : Space n)) ∂volume.toSphere := by
  let T : sphere (0 : Space n) 1 → sphere (0 : Space n) 1 := fun w =>
    ⟨Q w, mem_sphere_zero_iff_norm.mpr ((Q.norm_map _).trans (norm_eq_of_mem_sphere w))⟩
  have hc : Continuous T := (Q.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht : MeasurePreserving T volume.toSphere volume.toSphere := by
    refine ⟨hc.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
      Measure.toSphere_apply' _ hs]
    congr 1
    refine Eq.trans ?_ (Q.measurePreserving.measure_preimage_emb
      Q.toHomeomorph.measurableEmbedding _)
    congr 1
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨a, ha, _, ⟨T w, hw, rfl⟩, (map_smul Q a (w : Space n)).symm⟩
    · rintro ⟨a, ha, _, ⟨w, hw, rfl⟩, h⟩
      let y : sphere (0 : Space n) 1 := ⟨Q.symm w, mem_sphere_zero_iff_norm.mpr
        ((Q.symm.norm_map _).trans (norm_eq_of_mem_sphere w))⟩
      have hy : T y = w := Subtype.ext (Q.apply_symm_apply _)
      refine ⟨a, ha, _, ⟨y, show T y ∈ s by rwa [hy], rfl⟩, Q.injective ?_⟩
      rw [map_smul, show Q (y : Space n) = w from Q.apply_symm_apply _]
      exact h
  have hi : Function.Injective T := fun _ _ h =>
    Subtype.ext (Q.injective (congrArg Subtype.val h))
  simp_rw [map_smul]
  exact ht.integral_comp (hc.measurableEmbedding hi) (fun w => f (R • (w : Space n)))

/-- Rotate by changing the axis of the second of two reflections. -/
def fluxRotation (v e : Space n) (t : ℝ) : Space n ≃ₗᵢ[ℝ] Space n :=
  (ℝ ∙ v).reflection.trans (ℝ ∙ (v + t • e)).reflection

/-- The path starts at the identity. -/
theorem fluxRotation_zero (v e x : Space n) : fluxRotation v e 0 x = x := by
  simp only [fluxRotation, zero_smul, add_zero, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_reflection]

/-- Explicit expression useful for differentiating the moving reflection. -/
private theorem rotation_formula (v e x : Space n) (t : ℝ) :
    fluxRotation v e t x =
      (2 * (⟪v + t • e, (ℝ ∙ v).reflection x⟫_ℝ / ‖v + t • e‖ ^ 2)) •
        (v + t • e) - (ℝ ∙ v).reflection x := by
  rw [fluxRotation, LinearIsometryEquiv.trans_apply, Submodule.reflection_singleton_apply,
    mul_smul, two_smul, two_smul]
  rfl

/-- Velocity of the rotation, valid even for parallel axes. -/
theorem fluxRotation_velocity (hv : ‖v‖ = 1) (e x : Space n) :
    HasDerivAt (fun t => fluxRotation v e t x)
      ((2 * ⟪x, v⟫_ℝ) • e + (-(2 * ⟪x, e⟫_ℝ)) • v) 0 := by
  let y := (ℝ ∙ v).reflection x
  have hy : y = (2 * ⟪x, v⟫_ℝ) • v - x := by
    unfold y
    rw [Submodule.reflection_singleton_apply, hv, real_inner_comm, mul_smul, two_smul, two_smul]
    simp
  have hvy : ⟪v, y⟫_ℝ = ⟪x, v⟫_ℝ := by
    rw [hy, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
      real_inner_comm v x]
    ring
  have hey : ⟪e, y⟫_ℝ = 2 * ⟪x, v⟫_ℝ * ⟪v, e⟫_ℝ - ⟪x, e⟫_ℝ := by
    rw [hy, inner_sub_right, real_inner_smul_right, real_inner_comm e v, real_inner_comm e x]
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add v
  have hd := (h.inner ℝ (hasDerivAt_const _ y)).fun_div h.norm_sq
    (by simp [hv])
  have h' := (((hd.const_mul 2).smul h).sub_const y)
  simp only [zero_smul, add_zero, one_smul, inner_zero_right, zero_add, hv, hvy, hey,
    one_pow, div_one, show 2 * (2 * ⟪x, v⟫_ℝ * ⟪v, e⟫_ℝ - ⟪x, e⟫_ℝ -
      ⟪x, v⟫_ℝ * (2 * ⟪v, e⟫_ℝ)) = -(2 * ⟪x, e⟫_ℝ) by ring, mul_one] at h'
  simp_rw [rotation_formula]
  exact h'

/-- The rotation depends smoothly on the step and the initial point near zero. -/
private theorem rotation_smooth (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (p : ℝ × Space n)
    (hp : p.1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ContDiffAt ℝ 1 (fun q : ℝ × Space n => fluxRotation v e q.1 q.2) p := by
  have h₀ : v + p.1 • e ≠ 0 := by
    intro h
    have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, hv, norm_smul, he, mul_one, Real.norm_eq_abs] at h'
    linarith only [h', abs_le.mpr (show -(1 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 2 from hp)]
  have h₁ : ‖v + p.1 • e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h₀)
  simp_rw [rotation_formula]
  have ha : ContDiffAt ℝ 1 (fun q : ℝ × Space n => v + q.1 • e) p := by fun_prop
  have hb : ContDiffAt ℝ 1 (fun q : ℝ × Space n => (ℝ ∙ v).reflection q.2) p := by fun_prop
  exact ((contDiffAt_const.mul ((ha.inner ℝ hb).fun_div (ha.norm_sq ℝ) h₁)).fun_smul ha).sub hb

/-- A uniform local Lipschitz constant for a smooth observable along the rotation. -/
private theorem rotation_lip (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    {f : Space n → ℝ} (hf : ∀ x, ‖x‖ = R → ContDiffAt ℝ 1 f x) :
    ∃ K, ∀ x : Space n, ‖x‖ = R →
      LipschitzOnWith K (fun t => f (fluxRotation v e t x)) (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ sphere (0 : Space n) R
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_sphere _ _)
  have hl : LocallyLipschitzOn s (fun q => f (fluxRotation v e q.1 q.2)) := by
    intro p hp
    have hx := mem_sphere_zero_iff_norm.mp hp.2
    have h := hf _ (((fluxRotation v e p.1).norm_map p.2).trans hx)
    obtain ⟨K, t, ht, hl⟩ := (h.comp p (rotation_smooth hv he p hp.1)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hs
  refine ⟨K, fun x hx => LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  have hw := mem_sphere_zero_iff_norm.mpr hx
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
    hK.dist_le_mul (a, x) ⟨ha, hw⟩ (b, x) ⟨hb, hw⟩

/-- Differentiating a spherical integral along the rotation gives zero. -/
theorem sphere_rotation_deriv (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hR : 0 ≤ R)
    {f g : Space n → ℝ} (hf : ∀ x, ‖x‖ = R → ContDiffAt ℝ 1 f x)
    (hg : ContinuousOn g (sphere 0 R))
    (hd : ∀ x, ‖x‖ = R → HasDerivAt (fun t => f (fluxRotation v e t x)) (g x) 0) :
    Integrable (fun w : sphere (0 : Space n) 1 => g (R • (w : Space n))) volume.toSphere ∧
      (∫ w : sphere (0 : Space n) 1, g (R • (w : Space n)) ∂volume.toSphere) = 0 := by
  let x := fun w : sphere (0 : Space n) 1 => R • (w : Space n)
  have hx : Continuous x := by unfold x; fun_prop
  have hR' (w) : ‖x w‖ = R := by
    rw [show x w = R • (w : Space n) from rfl, norm_smul_of_nonneg hR,
      norm_eq_of_mem_sphere, mul_one]
  let F := fun t w => f (fluxRotation v e t (x w))
  have hc (t) : Continuous (F t) := by
    have hu : ContinuousOn f (sphere 0 R) :=
      fun y hy => (hf y (mem_sphere_zero_iff_norm.mp hy)).continuousAt.continuousWithinAt
    exact hu.comp_continuous ((fluxRotation v e t).continuous.comp hx)
      (fun w => mem_sphere_zero_iff_norm.mpr (((fluxRotation v e t).norm_map _).trans (hR' w)))
  obtain ⟨K, hl⟩ := rotation_lip hv he hf
  have hi : Integrable (F 0) volume.toSphere :=
    (hc 0).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg' : Continuous (fun w => g (x w)) :=
    hg.comp_continuous hx (fun w => mem_sphere_zero_iff_norm.mpr (hR' w))
  have hs : Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨hgi, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hs
    (.of_forall fun t => (hc t).aestronglyMeasurable) hi hg'.aestronglyMeasurable
    (bound := fun _ => (K : ℝ)) (.of_forall fun w => by
      simpa only [Real.nnabs_of_nonneg K.coe_nonneg, Real.toNNReal_coe] using hl _ (hR' w))
    (integrable_const _) (.of_forall fun w => hd _ (hR' w))
  refine ⟨hgi, hD.unique ?_⟩
  unfold F x
  simp_rw [sphere_integral_isometry]
  exact hasDerivAt_const _ _

end Weighted
