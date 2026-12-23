module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteEnergy

@[expose] public section

/-!
# Recovering the energy of an averaged function

Average over the three edges of a cube in succession. Each directional
derivative is a forward difference of a function averaged in the other
two directions. After Jensen's inequality, translation of those averages
costs only a boundary layer.
-/

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {B h : ℝ} {f : V → ℝ}

private def edge (h : ℝ) (i : Fin 3) (f : V → ℝ) (x : V) : ℝ :=
  (∫ t in Ioc 0 h, f (x+t • δ i)) / h

private theorem edge_int (hf : Continuous f) (h : ℝ) (i : Fin 3) (x : V) :
    IntegrableOn (fun t : ℝ => f (x+t • δ i)) (Ioc 0 h) :=
  (show Continuous (fun t : ℝ => f (x+t • δ i)) by fun_prop).integrableOn_Ioc

private theorem mean_bound {p q : ℝ → ℝ} {C : ℝ} (hh : 0 < h)
    (hp : IntegrableOn p (Ioc 0 h)) (hq : IntegrableOn q (Ioc 0 h))
    (hb : ∀ t ∈ Ioc 0 h, dist (p t) (q t) ≤ C) :
    dist ((∫ t in Ioc 0 h, p t) / h) ((∫ t in Ioc 0 h, q t) / h) ≤ C := by
  rw [dist_eq_norm, ← sub_div, ← integral_sub hp hq, norm_div, Real.norm_of_nonneg hh.le,
    div_le_iff₀ hh]
  have ha : ∀ t ∈ Ioc 0 h, ‖p t - q t‖ ≤ C := fun t ht => by
    rw [← dist_eq_norm]; exact hb t ht
  simpa only [Real.volume_real_Ioc, sub_zero, max_eq_left hh.le] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ha

private theorem edge_lip (hh : 0 < h) (hf : LipschitzWith 1 f) (i : Fin 3) :
    LipschitzWith 1 (edge h i f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply mean_bound hh (edge_int hf.continuous h i x) (edge_int hf.continuous h i y)
  intro t _
  simpa only [dist_add_right] using hf.dist_le_mul (x+t • δ i) (y+t • δ i)

private theorem edge_near (hh : 0 < h) (hf : LipschitzWith 1 f) (i : Fin 3) (x : V) :
    dist (edge h i f x) (f x) ≤ h := by
  have H := mean_bound (q := fun _ => f x) (C := h) hh (edge_int hf.continuous h i x)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) fun t ht => by
      have he := hf.dist_le_mul (x+t • δ i) x
      rw [NNReal.coe_one, one_mul, dist_self_add_left, norm_smul, OrthonormalBasis.norm_eq_one,
        mul_one, Real.norm_of_nonneg ht.1.le] at he
      exact he.trans ht.2
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le,
    mul_div_cancel_left₀ _ hh.ne'] at H
  exact H

private theorem edge_comm (hf : Continuous f) (h : ℝ) (i j : Fin 3) :
    edge h i (edge h j f) = edge h j (edge h i f) := by
  funext x
  let F (s t : ℝ) := f (x+s • δ i+t • δ j)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc 0 h))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold edge
  rw [integral_div, integral_div h (fun t => ∫ s in Ioc 0 h, f (x+t • δ j+s • δ i)),
    integral_integral_swap (f := F) hi]
  simp only [F, add_right_comm x (_ • δ i) (_ • δ j)]

private theorem edge_deriv (hh : 0 < h) (hf : Continuous f) (i : Fin 3) (x : V) :
    HasLineDerivAt ℝ (edge h i f) ((f (x+h • δ i) - f x)/h) x (δ i) := by
  let F (t : ℝ) := f (x+t • δ i)
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, F s
  have hc : Continuous F := by unfold F; fun_prop
  have hd (t : ℝ) : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : (fun t : ℝ => edge h i f (x+t • δ i)) = fun t => (P (t+h) - P t)/h := by
    funext t
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t (t+h))
    unfold P edge
    rw [← ha, add_sub_cancel_left, ← intervalIntegral.integral_of_le hh.le]
    have hb := intervalIntegral.integral_comp_add_left (a := 0) (b := h) F t
    rw [add_zero] at hb
    rw [← hb]
    simp only [F, add_smul, add_assoc]
  unfold HasLineDerivAt
  rw [he]
  have hd' := (hd h).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).add_const h) (by simp)
  simpa only [Function.comp_def, Pi.sub_apply, F, zero_smul, add_zero, mul_one] using
    ((hd'.sub (hd 0)).div_const h)

private theorem mean_sq (hh : 0 < h) {p : ℝ → ℝ} (hp : Continuous p) :
    ((∫ t in Ioc 0 h, p t) / h)^2 ≤ (∫ t in Ioc 0 h, (p t)^2) / h := by
  let a := (∫ t in Ioc 0 h, p t) / h
  have hl : Continuous (fun t => 2*a*p t-a^2) := by fun_prop
  have hr : Continuous (fun t => (p t)^2) := by fun_prop
  have hi := setIntegral_mono_on (μ := volume) (s := Ioc 0 h)
    hl.integrableOn_Ioc hr.integrableOn_Ioc measurableSet_Ioc
    (fun t _ => by nlinarith only [sq_nonneg (p t-a)])
  have hc : Continuous (fun t => 2*a*p t) := by fun_prop
  rw [integral_sub hc.integrableOn_Ioc continuous_const.integrableOn_Ioc, integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le, smul_eq_mul] at hi
  rw [le_div_iff₀ hh]
  apply le_trans _ hi
  unfold a
  field_simp
  exact le_of_eq (by ring)

private def stencil (h : ℝ) (i : Fin 3) (f : V → ℝ) (x : V) : ℝ :=
  ((f (x+h • δ i) - f x)/h)^2

private theorem stencil_cont (hf : Continuous f) (h : ℝ) (i : Fin 3) :
    Continuous (stencil h i f) := by unfold stencil; fun_prop

private theorem stencil_average (hh : 0 < h) (hf : Continuous f) (i j : Fin 3) (x : V) :
    stencil h i (edge h j f) x ≤ edge h j (stencil h i f) x := by
  let p (t : ℝ) := (f (x+h • δ i+t • δ j) - f (x+t • δ j))/h
  have hc : Continuous p := by unfold p; fun_prop
  have H := mean_sq hh hc
  unfold p at H
  rw [integral_div, integral_sub (edge_int hf h j (x+h • δ i)) (edge_int hf h j x),
    sub_div] at H
  simpa only [edge, stencil, add_right_comm x (h • δ i)] using H

private theorem ball_int (hf : Continuous f) (B : ℝ) :
    IntegrableOn f (ball (0:V) B) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:V) B)).mono_set
    ball_subset_closedBall

private theorem shift_integral (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (R : ℝ) {v : V} (hv : ‖v‖ ≤ h) :
    (∫ x in ball (0:V) R, f (x+v)) ≤ ∫ x in ball (0:V) (R+h), f x := by
  let F := (ball (0:V) (R+h)).indicator f
  have hi : Integrable F := (ball_int hf _).integrable_indicator measurableSet_ball
  have hi' := hi.comp_add_right v
  have he : (∫ x in ball (0:V) R, f (x+v)) = ∫ x in ball (0:V) R, F (x+v) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hx' : x+v ∈ ball (0:V) (R+h) := mem_ball_zero_iff.mpr
      ((norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp hx) hv))
    exact (indicator_of_mem hx' f).symm
  rw [he]
  have hn : 0 ≤ᵐ[volume] (fun x => F (x+v)) :=
    Eventually.of_forall fun _ => indicator_nonneg (fun x _ => hp x) _
  apply (setIntegral_le_integral hi' hn).trans_eq
  rw [integral_add_right_eq_self]
  exact integral_indicator measurableSet_ball

private theorem edge_integral (hh : 0 < h) (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (j : Fin 3) (R : ℝ) :
    IntegrableOn (edge h j f) (ball (0:V) R) ∧
    (∫ x in ball (0:V) R, edge h j f x) ≤ ∫ x in ball (0:V) (R+h), f x := by
  let F (x : V) (t : ℝ) := f (x+t • δ j)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (ball (0:V) R)).prod (volume.restrict (Ioc 0 h))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0:V) R).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  refine ⟨hi.integral_prod_left.div_const h, ?_⟩
  have hb : (∫ t in Ioc 0 h, ∫ x in ball (0:V) R, F x t) ≤
      ∫ _t in Ioc 0 h, ∫ x in ball (0:V) (R+h), f x := by
    refine setIntegral_mono_on hi.integral_prod_right continuous_const.integrableOn_Ioc
      measurableSet_Ioc fun t ht => ?_
    apply shift_integral hf hp R
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, OrthonormalBasis.norm_eq_one, mul_one]
    exact ht.2
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le,
    mul_comm h] at hb
  unfold edge
  rw [integral_div, integral_integral_swap (f := F) hi, div_le_iff₀ hh]
  exact hb

private theorem stencil_integral (hh : 0 < h) (hf : LipschitzWith 1 f)
    (i j : Fin 3) (R : ℝ) :
    (∫ x in ball (0:V) R, stencil h i (edge h j f) x) ≤
      ∫ x in ball (0:V) (R+h), stencil h i f x := by
  obtain ⟨ha,hb⟩ := edge_integral hh (stencil_cont hf.continuous h i)
    (fun _ => sq_nonneg _) j R
  exact (setIntegral_mono_on (ball_int (stencil_cont (edge_lip hh hf j).continuous h i) R)
    ha measurableSet_ball (fun x _ => stencil_average hh hf.continuous i j x)).trans hb

private def boxMean (h : ℝ) (f : V → ℝ) : V → ℝ :=
  edge h 0 (edge h 1 (edge h 2 f))

private theorem boxMean_lip (hh : 0 < h) (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (boxMean h f) :=
  edge_lip hh (edge_lip hh (edge_lip hh hf 2) 1) 0

private theorem boxMean_near (hh : 0 < h) (hf : LipschitzWith 1 f) (x : V) :
    |boxMean h f x - f x| ≤ 3*h := by
  have ha := edge_near hh hf 2 x
  have hb := edge_near hh (edge_lip hh hf 2) 1 x
  have hc := edge_near hh (edge_lip hh (edge_lip hh hf 2) 1) 0 x
  rw [← Real.dist_eq]
  apply (dist_triangle _ (edge h 1 (edge h 2 f) x) _).trans
  apply (add_le_add hc ((dist_triangle _ (edge h 2 f x) _).trans (add_le_add hb ha))).trans
  exact le_of_eq (by ring)

private theorem boxMean_face (hh : 0 < h) (hf : LipschitzWith 1 f) (i : Fin 3) :
    ∃ j k : Fin 3, boxMean h f = edge h i (edge h j (edge h k f)) := by
  unfold boxMean
  fin_cases i
  · exact ⟨1,2,rfl⟩
  · exact ⟨0,2,edge_comm (edge_lip hh hf 2).continuous h 0 1⟩
  · refine ⟨0,1,?_⟩
    rw [edge_comm hf.continuous h 1 2, edge_comm (edge_lip hh hf 1).continuous h 0 2]
    rfl

private theorem boxMean_core (hh : 0 < h) (hf : LipschitzWith 1 f) (R : ℝ) :
    (∫ x in ball (0:V) R, ‖fderiv ℝ (boxMean h f) x‖^2) ≤
      ∫ x in ball (0:V) (R+h+h), ∑ i, stencil h i f x := by
  choose j k hface using boxMean_face hh hf
  let F (i : Fin 3) := edge h (j i) (edge h (k i) f)
  have hF (i : Fin 3) : LipschitzWith 1 (F i) :=
    edge_lip hh (edge_lip hh hf (k i)) (j i)
  have ha (i : Fin 3) (_ : i ∈ Finset.univ) :
      IntegrableOn (stencil h i (F i)) (ball (0:V) R) :=
    ball_int (stencil_cont (hF i).continuous h i) R
  have hb (i : Fin 3) (_ : i ∈ Finset.univ) :
      IntegrableOn (stencil h i f) (ball (0:V) (R+h+h)) :=
    ball_int (stencil_cont hf.continuous h i) _
  have he : (∫ x in ball (0:V) R, ‖fderiv ℝ (boxMean h f) x‖^2) =
      ∫ x in ball (0:V) R, ∑ i, stencil h i (F i) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      ((boxMean_lip hh hf).ae_differentiableAt (μ := volume))] with x hd
    have ht : ∑ i, (fderiv ℝ (boxMean h f) x (δ i))^2 =
        ‖fderiv ℝ (boxMean h f) x‖^2 := by
      simpa only [inner_gradient_left,
        show ‖gradient (boxMean h f) x‖ = ‖fderiv ℝ (boxMean h f) x‖ by
          rw [gradient, LinearIsometryEquiv.norm_map]] using
          (δ).sum_sq_inner_left (gradient (boxMean h f) x)
    rw [← ht]
    apply Finset.sum_congr rfl
    intro i _
    have haxis : HasLineDerivAt ℝ (boxMean h f)
        ((F i (x+h • δ i) - F i x)/h) x (δ i) := by
      rw [hface i]
      exact edge_deriv hh (hF i).continuous i x
    rw [(hd.hasFDerivAt.hasLineDerivAt (δ i)).unique haxis]
    rfl
  rw [he, integral_finsetSum _ ha, integral_finsetSum _ hb]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (stencil_integral hh (edge_lip hh hf (k i)) i (j i) R).trans
    (stencil_integral hh hf i (k i) (R+h))

theorem shell_energy {R : ℝ} (hf : LipschitzWith 1 f) (hR : 0 ≤ R) (hr : R ≤ B) :
    dirichlet B f ≤ dirichlet R f + (B^3 - R^3) := by
  have hp (x : V) : ‖fderiv ℝ f x‖^2 ≤ 1 := by
    simpa only [NNReal.coe_one, one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf) 2
  have hi : IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) (ball (0:V) B) := by
    refine (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
      ((measurable_fderiv ℝ f).norm.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp x
  have hs : ball (0:V) R ⊆ ball (0:V) B := ball_subset_ball hr
  have hv (r : ℝ) (hr' : 0 ≤ r) : volume.real (ball (0:V) r) = r^3 * (Real.pi*4/3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr', ENNReal.toReal_ofReal (by positivity)]
  have ht := setIntegral_mono_on
    (hi.mono_set (show ball (0:V) B \ ball 0 R ⊆ ball 0 B from sdiff_subset))
    ((integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono_set sdiff_subset)
    (measurableSet_ball.diff measurableSet_ball) (fun x _ => hp x)
  rw [setIntegral_sdiff measurableSet_ball hi hs, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_sdiff hs measurableSet_ball measure_ball_lt_top.ne,
    hv B (hR.trans hr), hv R hR] at ht
  unfold dirichlet
  rw [← sub_le_iff_le_add', ← mul_sub]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3/(4*Real.pi))).trans_eq
  field_simp

/-- The exact volume loss of the three-step boundary layer. -/
theorem meshEnergy_recovery_shell (hf : LipschitzWith 1 f) (n : ℕ) (hB : 3 * step n ≤ B) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, |g x - f x| ≤ 3 * step n) ∧
      dirichlet B g ≤ meshEnergy B n f + (B^3 - (B-3*step n)^3) := by
  have hh := step_pos n
  have hg := boxMean_lip hh hf
  refine ⟨boxMean (step n) f, hg, boxMean_near hh hf, ?_⟩
  have hi := boxMean_core hh hf (B-3*step n)
  rw [show B-3*step n+step n+step n = B-step n by ring] at hi
  apply (shell_energy hg (sub_nonneg.mpr hB) (sub_le_self _ (by positivity))).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3/(4*Real.pi))) _

/-- A uniform recovery bound, including meshes too coarse for an interior cube. -/
theorem meshEnergy_recovery_nine (hf : LipschitzWith 1 f) (n : ℕ) (hB : 0 ≤ B) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, |g x - f x| ≤ 3 * step n) ∧
      dirichlet B g ≤ meshEnergy B n f + 9 * B^2 * step n := by
  have hh := step_pos n
  by_cases hc : 3 * step n ≤ B
  · obtain ⟨g,hg,he,hi⟩ := meshEnergy_recovery_shell hf n hc
    refine ⟨g,hg,he,hi.trans (add_le_add_right ?_ _)⟩
    nlinarith only [mul_nonneg (sq_nonneg (step n)) (show 0 ≤ B-step n by linarith)]
  · refine ⟨f,hf,fun x => by simp only [sub_self,abs_zero]; positivity,?_⟩
    have hi := shell_energy hf (le_refl 0) hB
    have hz : dirichlet 0 f = 0 := by simp [dirichlet]
    have hm : 0 ≤ meshEnergy B n f :=
      mul_nonneg (by positivity) (integral_nonneg fun x => pointCost_nonneg n f x)
    rw [hz, zero_pow (by decide : 3 ≠ 0), sub_zero, zero_add] at hi
    refine hi.trans (le_add_of_nonneg_of_le hm ?_)
    nlinarith only [mul_nonneg (sq_nonneg B) (show 0 ≤ 9*step n-B by linarith)]

theorem meshEnergy_recovery (hf : LipschitzWith 1 f) (n : ℕ) (hB : 4 * step n < B) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, |g x - f x| ≤ 3 * step n) ∧
      dirichlet B g ≤ meshEnergy B n f + 12 * B^2 * step n := by
  have hh := step_pos n
  obtain ⟨g,hg,he,hi⟩ := meshEnergy_recovery_nine hf n (B := B) (by linarith)
  refine ⟨g,hg,he,hi.trans (add_le_add_right ?_ _)⟩
  gcongr
  norm_num

end Neumann
