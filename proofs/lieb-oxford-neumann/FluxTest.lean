module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FluxMoment

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h : ℝ} {v w : V}
variable {L : ℝ} {x a : V} {n : ℕ}

variable {K : ℝ≥0} {f : V → ℝ}

private theorem flux_ae (hh : 0 < h) (L : ℝ) (n : ℕ) (a : V) :
    ∀ᵐ y ∂volume.restrict (ball (0:V) L),
      HasGradientAt (testPotential n h L a) (testVector n h L a y) y ∧
      DifferentiableAt ℝ (testVector n h L a) y ∧
      fluxDiv (testVector n h L a) y = -testDensity n h a y := by
  apply ae_restrict_of_ae
  filter_upwards [newtField_ae_regular 0 h] with y hy
  rw [sub_zero] at hy
  exact test_jet hh hy.1 hy.2

private theorem weak_vector {F : V → V} {q : V → ℝ} (hl : 0 < L)
    (hm : Measurable F) (hK : ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 L))
    (ht : ∀ x, ‖x‖ = L → ⟪x,F x⟫ = 0)
    (hd : ∀ᵐ y ∂volume.restrict (ball (0:V) L), DifferentiableAt ℝ F y ∧ fluxDiv F y = -q y)
    (hf : LipschitzOnWith K f (closedBall 0 L))
    (hi : IntegrableOn (fun y => q y * f y) (ball 0 L)) :
    IntegrableOn (fun y => ⟪F y,gradient f y⟫) (ball 0 L) ∧
    (∫ y in ball (0:V) L, ⟪F y,gradient f y⟫) = ∫ y in ball (0:V) L, q y*f y := by
  obtain ⟨K',hF⟩ := hK
  obtain ⟨p,hp,he⟩ := hf.extend_real
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) L).exists_bound_of_continuousOn hF.continuousOn
  have hc : Controlled L F |C| (fun _ => K') := by
    refine ⟨abs_nonneg _,fun x hx => (hC x (mem_closedBall_zero_iff.mpr hx)).trans
      (le_abs_self _),hm,integrableOn_const,?_,hd.mono fun _ hx => hx.1⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    refine ⟨K'.coe_nonneg, fun y hy => ?_⟩
    simpa only [dist_eq_norm] using hF.dist_le_mul y (mem_closedBall_zero_iff.mpr hy)
      x (ball_subset_closedBall hx)
  have hj : IntegrableOn (fun y => ⟪F y,gradient f y⟫) (ball 0 L) := by
    refine (integrableOn_const (C := |C| *(K : ℝ)) measure_ball_lt_top.ne).mono'
      (hm.inner (measurable_gradient_three f)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (hc.bdd x (mem_ball_zero_iff.mp hx).le) ?_ (norm_nonneg _) hc.pos)
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hf
  obtain ⟨_,_,hw⟩ := controlled_test hc hp
  have ha : fluxDiv (fun y => p y • F y) =ᵐ[volume.restrict (ball (0:V) L)]
      (fun y => ⟪F y,gradient f y⟫ - q y*f y) := by
    filter_upwards [hd,ae_restrict_of_ae (hp.ae_differentiableAt (μ := volume)),
      ae_restrict_mem measurableSet_ball] with y hy hpy hyL
    have heq : f =ᶠ[𝓝 y] p := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isOpen_ball.mem_nhds hyL, he.mono ball_subset_closedBall⟩
    rw [fluxDiv_smul hpy hy.1,hy.2,heq.gradient_eq,heq.eq_of_nhds,real_inner_comm,
      inner_gradient_left]
    ring
  have hz := ball_flux_zero hl hw ((hj.sub hi).congr ha.symm)
    (fun x hx => by rw [real_inner_smul_right,ht x hx,mul_zero])
  rw [integral_congr_ae ha, integral_sub hj hi] at hz
  exact ⟨hj,sub_eq_zero.mp hz⟩

theorem weak_dipole (n : ℕ) (a : V) (hh : 0 < h) (hl : h < L)
    (hf : LipschitzOnWith K f (closedBall 0 L)) :
    IntegrableOn (fun y => ⟪testVector n h L a y,gradient f y⟫) (ball 0 L) ∧
    (∫ y in ball (0:V) L, ⟪testVector n h L a y,gradient f y⟫) =
      ∫ y in ball (0:V) h, testDensity n h a y * f y := by
  have hi := density_integrable n a hh (hf.continuousOn.mono (closedBall_subset_closedBall hl.le))
  have hw := weak_vector (hh.trans hl) (test_continuous n a hh L).1.measurable
    (test_lipschitz n a hh hl).1 (fun x hx => (test_tangent n hh hl a hx).1)
    ((flux_ae hh L n a).mono fun _ hx => hx.2) hf hi.integrableOn
  refine ⟨hw.1,hw.2.trans ?_⟩
  have hz {t : ℝ} (ht : h ≤ t) :
      (∫ y in ball (0:V) t, testDensity n h a y * f y) = ∫ y, testDensity n h a y * f y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp only [mem_ball_zero_iff,not_lt] at hy
    simp [testDensity,(ht.trans hy).not_gt]
  rw [hz hl.le,hz le_rfl]


private theorem test_sq_bound (n : ℕ) (a : V) (hh : 0 < h) (hl : h < L)
    (moment : (∫ y in ball (0:V) h, testDensity n h a y * ⟪a,y⟫) =
      4*Real.pi*h^3*‖a‖^2) :
    IntegrableOn (fun y => ‖testVector n h L a y‖^2) (ball 0 L) ∧
    (∫ y in ball (0:V) L, ‖testVector n h L a y‖^2) ≤
      (1+2*h^3/L^3+3/((n:ℝ)+2))*(4*Real.pi*h^3*‖a‖^2) := by
  let P := testPotential n h L a
  let W := testVector n h L a
  let q := testDensity n h a
  let C := 1+2*h^3/L^3+3/((n:ℝ)+2)
  obtain ⟨K,hK⟩ := (test_lipschitz n a hh hl).2
  obtain ⟨hi,he⟩ := weak_dipole n a hh hl hK
  have hw : (fun y => ⟪W y,gradient P y⟫) =ᵐ[volume.restrict (ball (0:V) L)]
      fun y => ‖W y‖^2 := by
    filter_upwards [flux_ae hh L n a] with y hy
    unfold P W
    rw [hy.1.gradient,real_inner_self_eq_norm_sq]
  refine ⟨hi.congr hw, ?_⟩
  rw [← integral_congr_ae hw, he, ← moment, ← integral_const_mul]
  have h1 := density_integrable n a hh
    (show ContinuousOn P (closedBall 0 h) from (test_continuous n a hh L).2.continuousOn)
  have h2 := density_integrable n a hh
    (show ContinuousOn (fun y : V => ⟪a,y⟫) (closedBall 0 h) by fun_prop)
  refine integral_mono_ae h1.integrableOn (h2.const_mul C).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hj := mem_ball_zero_iff.mp hy
  have hq : 0 ≤ q y * ⟪a,y⟫ := by
    unfold q testDensity fluxS
    rw [ite_eq_left hj,mul_assoc,← sq]
    positivity
  have hp : fluxP n h L ‖y‖ ≤ C := by
    unfold fluxP C
    rw [max_eq_left hj.le,div_self (by positivity : h^3 ≠ 0)]
    exact add_le_add_right (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))) _
  change q y * (fluxP n h L ‖y‖ * ⟪a,y⟫) ≤ C * (q y * ⟪a,y⟫)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right hp hq

/-- The square inequality tested against a field tangent to the outer sphere.
No boundary values are prescribed for the competitor. -/
theorem localized_flux (n : ℕ) (a : V) (hh : 0 < h) (hl : h < L)
    (hf : LipschitzOnWith K f (closedBall 0 L)) :
    2*h^2*(∫ x in ball (0:V) h, testDensity n h a x * (f x - f 0)) -
      h^4*(1+2*h^3/L^3+3/((n:ℝ)+2))*(4*Real.pi*h^3*‖a‖^2) ≤
      ∫ x in ball (0:V) L, ‖fderiv ℝ f x‖^2 := by
  let W := testVector n h L a
  let g := fun y => f y - f 0
  have hg : LipschitzOnWith K g (closedBall 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [g, dist_sub_right] using hf.dist_le_mul x hx y hy
  obtain ⟨hi,he⟩ := weak_dipole n a hh hl hg
  obtain ⟨hj,hb⟩ := test_sq_bound n a hh hl (density_moment n a hh)
  have hE : IntegrableOn (fun y => ‖fderiv ℝ f y‖^2) (ball 0 L) := by
    refine (integrableOn_const (C := (K:ℝ)^2) measure_ball_lt_top.ne).mono'
      (((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall) hf) 2
  rw [← he, mul_assoc (h^4)]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h^4)) _).trans ?_
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono_ae ((hi.const_mul _).sub (hj.const_mul _)) hE ?_
  filter_upwards with y
  have hx := sq_nonneg ‖h^2 • W y - gradient g y‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hx
  have hu : ‖gradient g y‖ = ‖fderiv ℝ f y‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact congrArg norm (fderiv_sub_const (𝕜 := ℝ) (f 0))
  rw [hu] at hx
  change 2*h^2*⟪W y,gradient g y⟫ - h^4*‖W y‖^2 ≤ ‖fderiv ℝ f y‖^2
  linarith only [hx]

end Neumann
