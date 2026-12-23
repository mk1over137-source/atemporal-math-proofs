module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateScore

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => WithLp 2 (ℝ × W)
local notation "H" => ℝ × ℝ
variable {a b : ℝ} {e : V}

/-!
We use height and half the square of the transverse radius. The
projection of volume has density 2π in these variables. Transforming
back to distance and polar cosine has a polynomial Jacobian, also
at the poles.
-/

private def axCoord (e x : V) : H :=
  (⟪x,e⟫_ℝ, (‖x‖^2 - ⟪x,e⟫_ℝ^2)/2)

private theorem axIso (he : ‖e‖ = 1) :
    ∃ U : Y ≃ₗᵢ[ℝ] V, ∀ z : ℝ, ∀ y : W,
      axCoord e (U (WithLp.toLp 2 (z,y))) = (z, ‖y‖^2/2) := by
  have hn : Module.finrank ℝ Y = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × W)).finrank_eq,Module.finrank_prod,
      finrank_euclideanSpace_fin,Module.finrank_self]
  let A := ((stdOrthonormalBasis ℝ Y).reindex (finCongr hn)).repr
  let j : Y := WithLp.toLp 2 ((1:ℝ), (0:W))
  have hj : ‖A j‖ = ‖e‖ := by rw [A.norm_map,he]; simp [j]
  let U := A.trans (Submodule.span ℝ {A j - e})ᗮ.reflection
  have hu : U j = e := Submodule.reflection_sub hj
  refine ⟨U,?_⟩
  intro z y
  unfold axCoord
  rw [← hu,U.inner_map_map,U.norm_map,WithLp.prod_inner_apply]
  simp [j,WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs]

private theorem radial_square (g : ℝ → ℝ) :
    (∫ y : W, g (‖y‖^2/2)) = 2*Real.pi * ∫ t in Ici (0:ℝ), g t := by
  let f (r : ℝ) := r^2/2
  have h : f '' Ici (0:ℝ) = Ici 0 := by
    ext t
    constructor
    · rintro ⟨r,_,rfl⟩
      exact mem_Ici.mpr (by unfold f; positivity)
    · intro ht
      have ht' := mem_Ici.mp ht
      refine ⟨Real.sqrt (2*t), Real.sqrt_nonneg _, ?_⟩
      unfold f
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) : HasDerivWithinAt f r (Ici 0) r := by
    apply HasDerivAt.hasDerivWithinAt
    convert! (((hasDerivAt_id' r).pow 2).div_const 2) using 1
    norm_num
  have hm : MonotoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2) (by norm_num)
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ici hd hm g
  rw [h,integral_Ici_eq_integral_Ioi (x := 0) (f := fun r => r • g (f r))] at hi
  rw [integral_fun_norm_addHaar volume (fun r => g (r^2/2)), hi]
  simp only [finrank_euclideanSpace_fin,Measure.real,EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1),
    ENNReal.toReal_ofReal Real.pi_pos.le,one_pow,one_mul,show (2:ℕ)-1 = 1 by norm_num,
    pow_one,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,f]
  ring


private theorem axProjection (he : ‖e‖ = 1) {G : H → ℝ}
    (hi : Integrable (fun x => G (axCoord e x))) (hi' : Integrable G)
    (hneg : ∀ z s, s < 0 → G (z,s) = 0) :
    (∫ x, G (axCoord e x)) = 2*Real.pi * ∫ p, G p := by
  obtain ⟨U,hU⟩ := axIso he
  let T (p : ℝ × W) := U (WithLp.toLp 2 p)
  have ht : MeasurePreserving T := U.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ W)
  have hemb : MeasurableEmbedding T :=
    U.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (ℝ × W)).measurableEmbedding
  have hp : Integrable (fun p : ℝ × W => G (axCoord e (T p))) (volume.prod volume) :=
    (ht.integrable_comp_emb hemb).mpr hi
  rw [← ht.integral_comp hemb (fun x => G (axCoord e x)), Measure.volume_eq_prod,
    integral_prod _ hp, Measure.volume_eq_prod, integral_prod _ hi', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [T,hU]
  rw [radial_square (fun t => G (z,t))]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun s hs => hneg z s (lt_of_not_ge hs)

private def axMap (p : H) : H := (p.1*p.2, (p.1^2-(p.1*p.2)^2)/2)

private def axInv (p : H) : H := (Real.sqrt (p.1^2+2*p.2), p.1/Real.sqrt (p.1^2+2*p.2))

private def axD (p : H) : H →L[ℝ] H :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![p.2,p.1; p.1-(p.1*p.2)*p.2,-(p.1*p.2)*p.1]).toContinuousLinearMap

private theorem axDet (p : H) : |(axD p).det| = p.1^2 := by
  have h : (axD p).det = -(p.1^2) := by
    simp only [axD,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
      Matrix.det_fin_two_of]
    ring
  rw [h,abs_neg,abs_of_nonneg (sq_nonneg _)]

private theorem axDeriv (p : H) : HasFDerivAt axMap (axD p) p := by
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hg : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hm := hf.mul hg
  unfold axD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! hm.prodMk (((hf.mul hf).sub (hm.mul hm)).const_smul ((2:ℝ)⁻¹)) using 1
  · ext y <;> simp [axMap]
    ring
  · ext <;> simp <;> ring

private def axDom (a b : ℝ) : Set H := Icc a b ×ˢ Icc (-1:ℝ) 1

private theorem axLeft {p : H} (ha : 0 < a) (hp : p ∈ axDom a b) : axInv (axMap p) = p := by
  have h := ha.trans_le hp.1.1
  simp only [axInv,axMap,show (p.1*p.2)^2 + 2*((p.1^2-(p.1*p.2)^2)/2) = p.1^2 by ring,
    Real.sqrt_sq h.le,mul_div_cancel_left₀ _ h.ne',Prod.mk.eta]

private theorem axMapContinuous : Continuous axMap := by unfold axMap; fun_prop

private theorem axImageCompact (a b : ℝ) : IsCompact (axMap '' axDom a b) :=
  (isCompact_Icc.prod isCompact_Icc).image axMapContinuous

private theorem axImageCont (ha : 0 < a) : ContinuousOn axInv (axMap '' axDom a b) := by
  have hu : Continuous (fun p : H => Real.sqrt (p.1^2+2*p.2)) := by fun_prop
  apply hu.continuousOn.prodMk
  refine continuous_fst.continuousOn.div hu.continuousOn ?_
  rintro _ ⟨p,hp,rfl⟩
  change (axInv (axMap p)).1 ≠ 0
  rw [axLeft ha hp]
  exact (ha.trans_le hp.1.1).ne'

private theorem axImageNonneg {p : H} (hp : p ∈ axMap '' axDom a b) : 0 ≤ p.2 := by
  obtain ⟨q,hq,rfl⟩ := hp
  have hm : q.2^2 ≤ 1 := by nlinarith [hq.2.1,hq.2.2]
  simp only [axMap,mul_pow]
  exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) hm)) (by norm_num)

private theorem axChange (ha : 0 < a) (F : H → ℝ) :
    (∫ p in axMap '' axDom a b, F (axInv p)) =
      ∫ p in axDom a b, p.1^2 * F p := by
  have hi : InjOn axMap (axDom a b) := (show LeftInvOn axInv axMap (axDom a b)
    from fun _ hp => axLeft ha hp).injOn
  have hm : MeasurableSet (axDom a b) := measurableSet_Icc.prod measurableSet_Icc
  rw [integral_image_eq_integral_abs_det_fderiv_smul (f' := axD) volume hm
    (fun p _ => (axDeriv p).hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun hm
  intro p hp
  simp only [axLeft ha hp,axDet,smul_eq_mul]

private theorem axCoordInv (e x : V) : axInv (axCoord e x) = (‖x‖, ⟪x,e⟫_ℝ/‖x‖) := by
  simp only [axInv,axCoord,show ⟪x,e⟫_ℝ^2 + 2*((‖x‖^2-⟪x,e⟫_ℝ^2)/2) = ‖x‖^2 by ring,
    Real.sqrt_sq (norm_nonneg x)]

private theorem axCoordMem {x : V} (ha : 0 < a) (he : ‖e‖ = 1) (hx : ‖x‖ ∈ Icc a b) :
    axInv (axCoord e x) ∈ axDom a b := by
  rw [axCoordInv]
  have h := abs_real_inner_le_norm x e
  rw [he,mul_one] at h
  have hd := ha.trans_le hx.1
  exact ⟨hx,abs_le.mp (by rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]; exact h)⟩

private theorem axImageIff (ha : 0 < a) (he : ‖e‖ = 1) (x : V) :
    axCoord e x ∈ axMap '' axDom a b ↔ ‖x‖ ∈ Icc a b := by
  constructor
  · rintro ⟨p,hp,heq⟩
    have hi := axLeft ha hp
    rw [heq,axCoordInv] at hi
    rw [← hi] at hp
    exact hp.1
  · intro hx
    have h := (ha.trans_le hx.1).ne'
    refine ⟨_,axCoordMem ha he hx,?_⟩
    rw [axCoordInv]
    simp only [axMap,axCoord,mul_div_cancel₀ _ h]

private theorem axOrigin (ha : 0 < a) (he : ‖e‖ = 1) {F : H → ℝ}
    (hc : ContinuousOn F (axDom a b)) :
    (∫ x in {x : V | ‖x‖ ∈ Icc a b}, F (‖x‖, ⟪x,e⟫_ℝ/‖x‖)) =
    2*Real.pi * ∫ p in axDom a b, p.1^2 * F p := by
  let S : Set V := {x : V | ‖x‖ ∈ Icc a b}
  let T := axMap '' axDom a b
  let G := T.indicator (fun p => F (axInv p))
  have hm : MeasurableSet S := measurableSet_Icc.preimage continuous_norm.measurable
  have hk : IsCompact S := by
    refine (isCompact_closedBall (0:V) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) ?_
    exact fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have ht : IsCompact T := axImageCompact a b
  have hg : ContinuousOn (fun p => F (axInv p)) T := by
    apply hc.comp' (axImageCont ha)
    rintro _ ⟨p,hp,rfl⟩
    rw [axLeft ha hp]
    exact hp
  have hgi : Integrable G := (integrable_indicator_iff ht.measurableSet).mpr
    (hg.integrableOn_compact ht)
  have hgn (z s : ℝ) (hs : s < 0) : G (z,s) = 0 :=
    indicator_of_notMem (fun h => hs.not_ge (axImageNonneg h)) _
  have hax : Continuous (axCoord e) := by unfold axCoord; fun_prop
  have hax' : MapsTo (axCoord e) S T := fun x hx => (axImageIff ha he x).2 hx
  have hid : (fun x => G (axCoord e x)) =
      S.indicator (fun x => F (axInv (axCoord e x))) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [G,indicator_of_mem hx,indicator_of_mem (hax' hx)]
    · have hx' : axCoord e x ∉ T := fun h => hx ((axImageIff ha he x).1 h)
      simp only [G,indicator_of_notMem hx,indicator_of_notMem hx']
  have hi : Integrable (fun x => G (axCoord e x)) := by
    rw [hid, integrable_indicator_iff hm]
    exact (hg.comp' hax.continuousOn hax').integrableOn_compact hk
  have hi' := axProjection he hi hgi hgn
  rw [hid,integral_indicator hm] at hi'
  unfold G at hi'
  rw [integral_indicator ht.measurableSet] at hi'
  simp only [axCoordInv,T,S,axChange ha F] at hi'
  exact hi'

/-- Lebesgue measure of an axisymmetric shell in radius and polar cosine.
The polar axis is an arbitrary unit vector and the center is arbitrary. -/
theorem axial_band_integral {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {e : V} (he : ‖e‖ = 1) (v : V) {F : ℝ × ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b ×ˢ Icc (-1:ℝ) 1)) :
    (∫ x in {x : V | ‖x-v‖ ∈ Icc a b}, F (‖x-v‖, ⟪x-v,e⟫_ℝ/‖x-v‖)) =
      2*Real.pi * ∫ p in (Icc a b ×ˢ Icc (-1:ℝ) 1), p.1^2 * F p := by
  refine Eq.trans ?_ (axOrigin ha he hc)
  let S : Set V := {x | ‖x‖ ∈ Icc a b}
  have hm : MeasurableSet S := measurableSet_Icc.preimage continuous_norm.measurable
  have ht : MeasurableSet {x : V | ‖x-v‖ ∈ Icc a b} :=
    hm.preimage (measurable_id.sub measurable_const)
  rw [← integral_indicator ht,← integral_indicator hm]
  exact integral_sub_right_eq_self (S.indicator (fun x => F (‖x‖, ⟪x,e⟫_ℝ/‖x‖))) v

end Neumann
