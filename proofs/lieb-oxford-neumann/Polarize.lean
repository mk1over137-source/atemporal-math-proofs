module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteRate

@[expose] public section

/-!
# Angular reduction by polarization through a central plane

For four continuous functions with equal unordered pairs of values, the
two possible matchings are closed sets. Near a point every matching that
occurs also holds at the point itself. Thus the sums of squared increments
agree locally, including at ties. At differentiability points one can pass
to the limit in each direction, then integrate.
-/

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {B b s : ℝ} {v w e : V} {f g p q : V → ℝ}

private theorem angular_lip (hf : LipschitzWith 1 f) (R : V ≃ₗᵢ[ℝ] V) :
    LipschitzWith 1 (f ∘ R) := by
  simpa only [one_mul] using hf.comp R.lipschitzWith

theorem dirichlet_isometry (hf : LipschitzWith 1 f) (R : V ≃ₗᵢ[ℝ] V) (B : ℝ) :
    dirichlet B (f ∘ R) = dirichlet B f := by
  have hp : R ⁻¹' ball (0:V) B = ball (0:V) B := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, R.norm_map]
  have hi := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun x => ‖fderiv ℝ f x‖^2) (ball (0:V) B)
  rw [hp] at hi
  unfold dirichlet
  congr 1
  apply Eq.trans _ hi
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae
    (hf.ae_differentiableAt (μ := volume))] with x hx
  rw [(hx.hasFDerivAt.comp x R.hasFDerivAt).fderiv,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem dirichlet_int (hf : LipschitzWith 1 f) (B : ℝ) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) (ball (0:V) B) := by
  refine (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
    ((measurable_fderiv ℝ f).norm.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [NNReal.coe_one, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf) 2

private theorem closed_match {A : Set V} (hA : IsClosed A) (x : V) :
    ∀ᶠ y in 𝓝 x, y ∈ A → x ∈ A := by
  by_cases hx : x ∈ A
  · exact Eventually.of_forall fun _ _ => hx
  · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
    exact fun h => (hy h).elim

private theorem pair_increment (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hq : Continuous q)
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y)) (x : V) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      (t • (f y - f x))^2 + (t • (g y - g x))^2 =
      (t • (p y - p x))^2 + (t • (q y - q x))^2 := by
  filter_upwards [closed_match ((isClosed_eq hf hp).inter (isClosed_eq hg hq)) x,
    closed_match ((isClosed_eq hf hq).inter (isClosed_eq hg hp)) x] with y h₁ h₂
  intro t
  rcases hm y with h|h
  · obtain ⟨a,b⟩ := h₁ h
    rw [h.1, h.2, a, b]
  · obtain ⟨a,b⟩ := h₂ h
    rw [h.1, h.2, a, b, add_comm]

private theorem pair_norm (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hq : Continuous q)
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y))
    {x : V} (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (dp : DifferentiableAt ℝ p x) (dq : DifferentiableAt ℝ q x) :
    ‖fderiv ℝ f x‖^2 + ‖fderiv ℝ g x‖^2 = ‖fderiv ℝ p x‖^2 + ‖fderiv ℝ q x‖^2 := by
  have hs (u : V → ℝ) : ∑ i, (fderiv ℝ u x (δ i))^2 = ‖fderiv ℝ u x‖^2 := by
    simpa only [inner_gradient_left, show ‖gradient u x‖ = ‖fderiv ℝ u x‖ by
      rw [gradient, LinearIsometryEquiv.norm_map]] using (δ).sum_sq_inner_left (gradient u x)
  rw [← hs, ← hs g, ← hs p, ← hs q, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd {u : V → ℝ} (hu : DifferentiableAt ℝ u x) :=
    (hu.hasFDerivAt.hasLineDerivAt (δ i)).tendsto_slope_zero.pow 2
  have ht : Tendsto (fun t : ℝ => x + t • δ i) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (show Continuous (fun t : ℝ => x + t • δ i) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
  apply tendsto_nhds_unique_of_eventuallyEq ((hd df).add (hd dg)) ((hd dp).add (hd dq))
  filter_upwards [ht.eventually (pair_increment hf hg hp hq hm x)] with t ht'
  exact ht' t⁻¹

private theorem pair_energy (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hp : LipschitzWith 1 p) (hq : LipschitzWith 1 q)
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y)) (B : ℝ) :
    dirichlet B f + dirichlet B g = dirichlet B p + dirichlet B q := by
  unfold dirichlet
  rw [← mul_add, ← mul_add, ← integral_add (dirichlet_int hf B) (dirichlet_int hg B),
    ← integral_add (dirichlet_int hp B) (dirichlet_int hq B)]
  congr 1
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt,
    hp.ae_differentiableAt, hq.ae_differentiableAt] with x df dg dp dq
  exact pair_norm hf.continuous hg.continuous hp.continuous hq.continuous hm df dg dp dq


private def mirror (n : V) : V ≃ₗᵢ[ℝ] V :=
  (Submodule.span ℝ {n})ᗮ.reflection

private theorem mirror_square (n x : V) : mirror n (mirror n x) = x :=
  Submodule.reflection_reflection _ _

private theorem mirror_inner (n x : V) : ⟪mirror n x,n⟫_ℝ = -⟪x,n⟫_ℝ := by
  unfold mirror
  rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right]

private theorem mirror_plane {n x : V} (hx : ⟪x,n⟫_ℝ = 0) : mirror n x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx)

private def polarize (n : V) (f : V → ℝ) (x : V) : ℝ :=
  if 0 ≤ ⟪x,n⟫_ℝ then max (f x) (f (mirror n x)) else min (f x) (f (mirror n x))

private theorem polarize_pos {n x : V} (hx : 0 ≤ ⟪x,n⟫_ℝ) :
    polarize n f x = max (f x) (f (mirror n x)) := ite_eq_left hx

private theorem polarize_neg {n x : V} (hx : ⟪x,n⟫_ℝ ≤ 0) :
    polarize n f x = min (f x) (f (mirror n x)) := by
  rcases hx.eq_or_lt with h|h
  · rw [polarize_pos h.ge, mirror_plane h, max_self, min_self]
  · exact ite_eq_right (not_le.mpr h)

/-- The two prescriptions agree on the plane. A segment crossing the
plane can therefore be split without increasing its Lipschitz constant. -/
private theorem polarize_lip (hf : LipschitzWith 1 f) (n : V) :
    LipschitzWith 1 (polarize n f) := by
  have hu := hf.max (angular_lip hf (mirror n))
  have hl := hf.min (angular_lip hf (mirror n))
  rw [max_self] at hu hl
  have h₁ (x y : V) (hx : 0 ≤ ⟪x,n⟫_ℝ) (hy : 0 ≤ ⟪y,n⟫_ℝ) :
      dist (polarize n f x) (polarize n f y) ≤ dist x y := by
    rw [polarize_pos hx, polarize_pos hy]
    simpa only [NNReal.coe_one, one_mul, Function.comp_apply] using hu.dist_le_mul x y
  have h₂ (x y : V) (hx : ⟪x,n⟫_ℝ ≤ 0) (hy : ⟪y,n⟫_ℝ ≤ 0) :
      dist (polarize n f x) (polarize n f y) ≤ dist x y := by
    rw [polarize_neg hx, polarize_neg hy]
    simpa only [NNReal.coe_one, one_mul, Function.comp_apply] using hl.dist_le_mul x y
  have h₃ (x y : V) (hx : ⟪x,n⟫_ℝ ≤ 0) (hy : 0 ≤ ⟪y,n⟫_ℝ) :
      dist (polarize n f x) (polarize n f y) ≤ dist x y := by
    obtain ⟨z,hz,hp⟩ := (convex_segment x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) (f := fun u => ⟪u,n⟫_ℝ)
      (by fun_prop) (show 0 ∈ Icc ⟪x,n⟫_ℝ ⟪y,n⟫_ℝ from ⟨hx,hy⟩)
    exact (dist_triangle _ (polarize n f z) _).trans
      ((add_le_add (h₂ x z hx hp.le) (h₁ z y hp.ge hy)).trans_eq (dist_add_dist_of_mem_segment hz))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  rcases le_total ⟪x,n⟫_ℝ 0 with hx|hx <;> rcases le_total ⟪y,n⟫_ℝ 0 with hy|hy
  · exact h₂ x y hx hy
  · exact h₃ x y hx hy
  · rw [dist_comm, dist_comm x]
    exact h₃ y x hy hx
  · exact h₁ x y hx hy

private theorem polarize_pair (n : V) (f : V → ℝ) (x : V) :
    (polarize n f x = f x ∧ polarize n f (mirror n x) = f (mirror n x)) ∨
    (polarize n f x = f (mirror n x) ∧ polarize n f (mirror n x) = f x) := by
  rcases le_total 0 ⟪x,n⟫_ℝ with hx|hx
  · rw [polarize_pos hx, polarize_neg (show ⟪mirror n x,n⟫_ℝ ≤ 0 by
      rw [mirror_inner]; exact neg_nonpos.mpr hx), mirror_square]
    rcases le_total (f x) (f (mirror n x)) with h|h
    · exact Or.inr ⟨max_eq_right h,min_eq_right h⟩
    · exact Or.inl ⟨max_eq_left h,min_eq_left h⟩
  · rw [polarize_neg hx, polarize_pos (show 0 ≤ ⟪mirror n x,n⟫_ℝ by
      rw [mirror_inner]; exact neg_nonneg.mpr hx), mirror_square]
    rcases le_total (f x) (f (mirror n x)) with h|h
    · exact Or.inl ⟨min_eq_left h,max_eq_left h⟩
    · exact Or.inr ⟨min_eq_right h,max_eq_right h⟩

private theorem polarize_energy (hf : LipschitzWith 1 f) (n : V) (B : ℝ) :
    dirichlet B (polarize n f) = dirichlet B f := by
  have hg := polarize_lip hf n
  have hi := pair_energy hg (angular_lip hg (mirror n)) hf (angular_lip hf (mirror n))
    (polarize_pair n f) B
  rw [dirichlet_isometry hg, dirichlet_isometry hf] at hi
  linarith


/-- Polarization preserves energy and sends the two observations to opposite
rays at their original radii, with at least their original signed gap. -/
theorem angular_polarization (he : ‖e‖ = 1) (hf : LipschitzWith 1 f) (v w : V) (B : ℝ) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ f v ≤ g (‖v‖ • e) ∧
      g ((-‖w‖) • e) ≤ f w ∧ dirichlet B g = dirichlet B f := by
  let R := mirror (v - ‖v‖ • e)
  let y := R w
  let a := (-‖w‖) • e
  let n := y - a
  have hR : R v = ‖v‖ • e := Submodule.reflection_sub (by simp [norm_smul, he])
  have hv : R (‖v‖ • e) = v := by rw [← hR]; exact mirror_square _ _
  have hw : R y = w := mirror_square _ _
  have hy : ‖y‖ = ‖w‖ := R.norm_map w
  have hya : mirror n y = a := Submodule.reflection_sub (by simp [a, hy, norm_smul, he])
  have ha : mirror n a = y := by rw [← hya]; exact mirror_square _ _
  have hn : 0 ≤ ⟪e,n⟫_ℝ := by
    have hh := (abs_le.mp (abs_real_inner_le_norm e y)).1
    rw [he, hy, one_mul] at hh
    unfold n a
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact sub_nonneg.mpr hh
  have hp : 0 ≤ ⟪‖v‖ • e,n⟫_ℝ := by
    rw [real_inner_smul_left]
    exact mul_nonneg (norm_nonneg _) hn
  have hm : ⟪a,n⟫_ℝ ≤ 0 := by
    unfold a
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) hn
  have hF := angular_lip hf R
  refine ⟨polarize n (f ∘ R), polarize_lip hF n, ?_, ?_, ?_⟩
  · rw [polarize_pos hp, Function.comp_apply, hv]
    exact le_max_left ..
  · change polarize n (f ∘ R) a ≤ _
    rw [polarize_neg hm, ha, Function.comp_apply, Function.comp_apply, hw]
    exact min_le_right ..
  · exact (polarize_energy hF n B).trans (dirichlet_isometry hf R B)

/-- Reduction to opposite rays for the constrained gap problem. -/
theorem angular_reduction (_hB : 0 < B) (hs : 0 < s) (he : ‖e‖ = 1)
    (hf : LipschitzWith 1 f) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ (g : V → ℝ) (r t : ℝ), LipschitzWith 1 g ∧ 0 ≤ r ∧ r ≤ b ∧ 0 ≤ t ∧ t ≤ b ∧
      s ≤ r+t ∧ s ≤ g (r • e) - g ((-t) • e) ∧ dirichlet B g ≤ dirichlet B f := by
  obtain ⟨g,hg,hp,hm,hi⟩ := angular_polarization he hf v w B
  refine ⟨g,‖v‖,‖w‖,hg,norm_nonneg _,hv,norm_nonneg _,hw,?_,?_,hi.le⟩
  · have h := hf.dist_le_mul v w
    rw [Real.dist_eq, hd, abs_of_pos hs, NNReal.coe_one, one_mul, dist_eq_norm] at h
    exact h.trans (norm_sub_le v w)
  · exact hd.symm.le.trans (sub_le_sub hp hm)

end Neumann
