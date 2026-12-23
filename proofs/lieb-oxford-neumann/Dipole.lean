module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import SharpGap

@[expose] public section

/-!
# Angular and radial energy of an affine core with a dipole exterior

The surface law is the angular part of three-dimensional Lebesgue measure.
The radial normalization is 3 t² dt. The two choices of the linear term
in the exterior profile impose zero value or zero normal derivative at
the outer sphere.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)

private def onSphere (e : V ≃ₗᵢ[ℝ] V) (ω : Ω) : Ω :=
  ⟨e ω, by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact mem_sphere_zero_iff_norm.mp ω.2⟩

private theorem sphere_preserving (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (onSphere e) σ σ := by
  have hm : Measurable (onSphere e) := by
    exact (e.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  have hset : Ioo (0:ℝ) 1 • (Subtype.val '' (onSphere e ⁻¹' s)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨ω,hω,rfl⟩,rfl⟩
      exact mem_smul.mpr ⟨t,ht,_,⟨onSphere e ω,hω,rfl⟩,(e.map_smul t ω.val).symm⟩
    · intro hx
      obtain ⟨t,ht,_,⟨ω,hω,rfl⟩,he⟩ := mem_smul.mp hx
      have hi : onSphere e (onSphere e.symm ω) = ω := Subtype.ext (e.apply_symm_apply ω.val)
      refine mem_smul.mpr ⟨t,ht,_,⟨onSphere e.symm ω, ?_,rfl⟩,?_⟩
      · exact mem_preimage.mpr (hi.symm ▸ hω)
      · apply e.injective
        change e (t • e.symm ω.val) = e x
        rw [e.map_smul, e.apply_symm_apply, he]
  rw [hset, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

private theorem angular_eq_of_norm_eq {a b : V} (hab : ‖a‖ = ‖b‖) :
    (∫ ω : Ω, ⟪a,ω.val⟫^2 ∂σ) = ∫ ω : Ω, ⟪b,ω.val⟫^2 ∂σ := by
  let e := (Submodule.span ℝ {a - b})ᗮ.reflection
  have he : e a = b := Submodule.reflection_sub hab
  have hm := sphere_preserving e
  have hf : Continuous (fun ω : Ω => ⟪b,ω.val⟫^2) := by fun_prop
  have hi := integral_map (μ := σ) hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards with ω
  change ⟪a,ω.val⟫^2 = ⟪b,e ω.val⟫^2
  rw [← he, e.inner_map_map]

private theorem sphere_mass_ne : Measure.real σ univ ≠ 0 := by
  let _ : NeZero σ := ⟨(volume : Measure V).toSphere_ne_zero⟩
  exact measureReal_univ_pos.ne'

/-- Isotropy of the angular second moment, for an arbitrary vector. -/
theorem dipole_second_moment (a : V) :
    (⨍ ω : Ω, ⟪a,ω.val⟫^2 ∂σ) = ‖a‖^2/3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let g := fun (i : Fin 3) (ω : Ω) => ⟪‖a‖ • b i,ω.val⟫^2
  have hg (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (g i) σ := by
    have hc : Continuous (g i) := by unfold g; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (ω : Ω) : ∑ i, g i ω = ‖a‖^2 := by
    simp only [g, real_inner_smul_left, mul_pow, ← Finset.mul_sum, b.sum_sq_inner_right,
      mem_sphere_zero_iff_norm.mp ω.2, one_pow, mul_one]
  have hi (i : Fin 3) : (∫ ω : Ω, g i ω ∂σ) = ∫ ω : Ω, ⟪a,ω.val⟫^2 ∂σ :=
    angular_eq_of_norm_eq (by simp [norm_smul])
  have hm := integral_finsetSum Finset.univ hg
  simp only [hs, integral_const, smul_eq_mul, hi, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hm
  rw [average_eq, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff sphere_mass_ne]
  linarith

/-- The regular linear term may be chosen to prescribe the outer boundary condition. -/
def outerDipole (a : V) (K c : ℝ) (x : V) : ℝ :=
  (K * (1/‖x‖^3 + c)) * ⟪a,x⟫

/-- Gradient of the exterior profile at a positive radius in an arbitrary direction. -/
theorem outerDipole_gradient (a : V) (K c : ℝ) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    HasGradientAt (outerDipole a K c)
      ((K*(1/t^3+c)) • a - (3*K/t^3*⟪a,ω.val⟫) • ω.val) (t • ω.val) := by
  have hu : ‖ω.val‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hn : ‖t • ω.val‖ = t := by rw [norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one]
  have hx : t • ω.val ≠ 0 := norm_pos_iff.mp (hn.symm ▸ ht)
  have hr := (dist_gradient hx).hasFDerivAt
  simp only [sub_zero, hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hr
  have hd : HasDerivAt (fun s : ℝ => K * (1/s^3+c)) (-3*K/t^4) t := by
    convert (((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).pow 3)
      (show t^3 ≠ 0 by positivity)).add_const c).const_mul K using 1
    simp
    field_simp
  rw [← hn] at hd
  have hv := (hd.comp_hasFDerivAt (t • ω.val) hr).mul
    ((InnerProductSpace.toDual ℝ V a).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hv using 1 <;> try rfl
  ext v
  simp [hn]
  field_simp
  ring

private theorem sphere_vector_sq (a : V) (p q : ℝ) :
    (⨍ ω : Ω, ‖p • a - (q*⟪a,ω.val⟫) • ω.val‖^2 ∂σ) =
      (p^2+(q^2-2*p*q)/3)*‖a‖^2 := by
  have hi : Integrable (fun ω : Ω => ⟪a,ω.val⟫^2) σ := by
    have hc : Continuous (fun ω : Ω => ⟪a,ω.val⟫^2) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (ω : Ω) : ‖p • a - (q*⟪a,ω.val⟫) • ω.val‖^2 =
      p^2*‖a‖^2 + (q^2-2*p*q)*⟪a,ω.val⟫^2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp ω.2,
      real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_pow, sq_abs, sq_abs]
    ring
  have ha := dipole_second_moment a
  rw [average_eq, smul_eq_mul] at ha
  simp only [hp]
  rw [average_eq, smul_eq_mul, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, smul_eq_mul, integral_const_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ sphere_mass_ne, one_mul]
  linear_combination (q^2-2*p*q) * ha

/-- Mean squared gradient of the actual exterior potential on a sphere. -/
theorem outerDipole_mean_sq (a : V) (K c : ℝ) {t : ℝ} (ht : 0 < t) :
    (⨍ ω : Ω, ‖gradient (outerDipole a K c) (t • ω.val)‖^2 ∂σ) =
      K^2 * ‖a‖^2 * (2/t^6 + c^2) := by
  simp only [(outerDipole_gradient a K c ht _).gradient]
  rw [sphere_vector_sq]
  field_simp
  ring

/-- Normalized radial energy, with a linear interior and an exterior dipole. -/
def dipoleCost (a : V) (R L K c : ℝ) : ℝ :=
  R^3 * ‖a‖^2 + ∫ t in R..L, 3*t^2 *
    (⨍ ω : Ω, ‖gradient (outerDipole a K c) (t • ω.val)‖^2 ∂σ)

/-- Annular energy for arbitrary linear and inverse-cubic coefficients. -/
theorem dipoleCost_eq (a : V) {R L : ℝ} (hR : 0 < R) (hRL : R < L) (K c : ℝ) :
    dipoleCost a R L K c = R^3*‖a‖^2 +
      K^2 * ‖a‖^2 * (2*(1/R^3-1/L^3) + c^2*(L^3-R^3)) := by
  have hL := hR.trans hRL
  have hn : (0:ℝ) ∉ uIcc R L := by rw [uIcc_of_le hRL.le]; exact fun h => hR.not_ge h.1
  have hneg (t : ℝ) : t^(-4:ℤ) = (t^4)⁻¹ := by norm_num [zpow_neg]
  have hi : IntervalIntegrable (fun t : ℝ => 2*t^(-4:ℤ)) volume R L := by
    apply ContinuousOn.intervalIntegrable
    simp only [hneg]
    exact continuousOn_const.mul ((continuousOn_id.pow 4).inv₀
      (fun t ht => pow_ne_zero _ (fun h => hn (h ▸ ht))))
  have hj : IntervalIntegrable (fun t : ℝ => c^2*t^2) volume R L :=
    (show Continuous (fun t : ℝ => c^2*t^2) by fun_prop).intervalIntegrable _ _
  unfold dipoleCost
  congr 1
  calc
    _ = ∫ t in R..L, (3*K^2*‖a‖^2)*(2*t^(-4:ℤ)+c^2*t^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hRL.le]
      intro t ht
      have hp := hR.trans_le ht.1
      simp only [outerDipole_mean_sq a K c hp, hneg]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hj,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_zpow (.inr ⟨by norm_num, hn⟩), integral_pow]
      norm_num [zpow_neg]
      ring

/-- Radial derivative of the exterior profile. -/
theorem outerDipole_normal (a : V) (K c : ℝ) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    ⟪gradient (outerDipole a K c) (t • ω.val), ω.val⟫ =
      K * (c-2/t^3) * ⟪a,ω.val⟫ := by
  rw [(outerDipole_gradient a K c ht ω).gradient, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2]
  ring

/-- Vanishing outer value and cost for the Dirichlet extension of the affine core. -/
theorem dipole_dirichlet (a : V) {R L : ℝ} (hR : 0 < R) (hRL : R < L) :
    let K := R^3*L^3/(L^3-R^3)
    let c := -1/L^3
    (∀ ω : Ω, outerDipole a K c (R • ω.val) = ⟪a,R • ω.val⟫) ∧
    (∀ ω : Ω, outerDipole a K c (L • ω.val) = 0) ∧
    dipoleCost a R L K c = 3*K*‖a‖^2 := by
  have hL := hR.trans hRL
  have hpos : 0 < L^3-R^3 := sub_pos.mpr (pow_lt_pow_left₀ hRL hR.le (by norm_num))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    rw [outerDipole, norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
      Real.norm_of_nonneg hR.le]
    field_simp
    ring
  · intro ω
    rw [outerDipole, norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
      Real.norm_of_nonneg hL.le]
    ring
  · rw [dipoleCost_eq a hR hRL]
    field_simp
    ring

/-- Free outer trace, zero normal derivative, interface jump and cost of the Neumann test. -/
theorem dipole_neumann (a : V) {R L : ℝ} (hR : 0 < R) (hRL : R < L) :
    let K := R^3*L^3/(L^3+2*R^3)
    let c := 2/L^3
    (∀ ω : Ω, outerDipole a K c (R • ω.val) = ⟪a,R • ω.val⟫) ∧
    (∀ ω : Ω, ⟪gradient (outerDipole a K c) (L • ω.val),ω.val⟫ = 0) ∧
    (∀ ω : Ω, ⟪a,ω.val⟫ - ⟪gradient (outerDipole a K c) (R • ω.val),ω.val⟫ =
      3*K/R^3 * ⟪a,ω.val⟫) ∧
    dipoleCost a R L K c = 3*K*‖a‖^2 := by
  have hL := hR.trans hRL
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    rw [outerDipole, norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
      Real.norm_of_nonneg hR.le]
    field_simp
  · intro ω
    rw [outerDipole_normal a _ _ hL, sub_self, mul_zero, zero_mul]
  · intro ω
    rw [outerDipole_normal a _ _ hR]
    field_simp
    ring
  · rw [dipoleCost_eq a hR hRL]
    field_simp
    ring

end Neumann
