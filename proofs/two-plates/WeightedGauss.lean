-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedGaussCutoff

@[expose] public section

/-! # The divergence theorem on a Euclidean ball

Scalar integration by parts gives each diagonal term of the derivative.
Summing in an orthonormal basis recovers the outward flux on the sphere.
The field only needs to be locally Lipschitz.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {K : ℝ≥0} {p : Space n} {R : ℝ} {F : Space n → Space n}

/-- Each diagonal component is integrable on a ball. -/
theorem integrable_axial_component (hf : LipschitzWith K F) (p : Space n) (R : ℝ)
    (v : Space n) : IntegrableOn (fun x => ⟪fderiv ℝ F x v, v⟫_ℝ) (ball p R) := by
  have hm : Measurable (fun x => fderiv ℝ F x v) :=
    (ContinuousLinearMap.measurable_apply v).comp (measurable_fderiv ℝ F)
  refine IntegrableOn.of_bound measure_ball_lt_top
    (hm.aestronglyMeasurable.inner aestronglyMeasurable_const)
    ((K : ℝ) * ‖v‖ * ‖v‖) ?_
  filter_upwards with x
  have hb := (fderiv ℝ F x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hf) v
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Integrate one diagonal component by applying the scalar formula to the projection. -/
private theorem ball_component [Nontrivial (Space n)] (hf : LipschitzWith K F)
    (hR : 0 < R) (p v : Space n) :
    (∫ x in ball p R, ⟪fderiv ℝ F x v, v⟫_ℝ) = R ^ (n - 1) *
      ∫ w : sphere (0 : Space n) 1, ⟪F (p + R • (w : Space n)), v⟫_ℝ * ⟪v, (w : Space n)⟫_ℝ
        ∂volume.toSphere := by
  let L := innerSL ℝ v
  have h := ball_directional (L.lipschitzWith.comp hf) hR p v
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt] with x hx
    rw [fderiv_comp x L.differentiableAt hx, L.fderiv, ContinuousLinearMap.comp_apply]
    exact real_inner_comm _ _
  · apply congrArg (R ^ (n - 1) * ·)
    apply integral_congr_ae
    filter_upwards with w
    rw [Function.comp_apply, show L = innerSL ℝ v from rfl, innerSL_apply_apply,
      real_inner_comm (F _) v, real_inner_comm v (w : Space n)]

/-- The trace and the outward normal pairing are sums over the same basis. -/
private theorem ball_trace [Nontrivial (Space n)] (hf : LipschitzWith K F)
    (hR : 0 < R) (p : Space n) (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    (∫ x in ball p R, ∑ i, ⟪fderiv ℝ F x (b i), b i⟫_ℝ) = R ^ (n - 1) *
      ∫ w : sphere (0 : Space n) 1, ⟪F (p + R • (w : Space n)), (w : Space n)⟫_ℝ
        ∂volume.toSphere := by
  have hi (i : Fin n) : Integrable (fun w : sphere (0 : Space n) 1 =>
      ⟪F (p + R • (w : Space n)), b i⟫_ℝ * ⟪b i, (w : Space n)⟫_ℝ) volume.toSphere := by
    have hc := hf.continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_axial_component hf p R (b i))]
  simp_rw [ball_component hf hR p]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [b.sum_inner_mul_inner]

/-- The divergence integral on an open ball equals the surface integral of the
normal component. The angular measure is Mathlib's measure on the unit sphere. -/
theorem ball_divergence (hR : 0 < R) (hf : LocallyLipschitz F) :
    (∫ x in ball p R, ∑ i, ⟪fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) =
    R ^ (n - 1) * ∫ w : sphere (0 : Space n) 1,
      ⟪F (p + R • (w : Space n)), (w : Space n)⟫_ℝ ∂volume.toSphere := by
  by_cases hn : n = 0
  · subst n
    have hz : (volume : Measure (Space 0)).toSphere = 0 :=
      (Measure.toSphere_eq_zero_iff_finrank _).mpr (finrank_euclideanSpace_fin (𝕜 := ℝ))
    simp [hz]
  let : NeZero n := ⟨hn⟩
  obtain ⟨J, hj⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p R)
  obtain ⟨g, hg, he⟩ := hj.extend_finite_dimension
  refine Eq.trans ?_ ((ball_trace hg hR p (EuclideanSpace.basisFun (Fin n) ℝ)).trans ?_)
  · apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have he' : F =ᶠ[𝓝 x] g :=
      (he.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
    simp only [he'.fderiv_eq]
  · apply congrArg (R ^ (n - 1) * ·)
    apply integral_congr_ae
    filter_upwards with w
    have hw : p + R • (w : Space n) ∈ closedBall p R := by
      rw [mem_closedBall, dist_self_add_left, norm_smul_of_nonneg hR.le,
        norm_eq_of_mem_sphere, mul_one]
    rw [he hw]

end Weighted
