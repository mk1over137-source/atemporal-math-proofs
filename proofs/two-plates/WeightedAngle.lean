-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEnergy
public import WeightedMove

@[expose] public section

/-! # Polarization of two weighted penalties

The pairing of gradients and the central reflection adapt Mohan Kolli's
`lieb-oxford-neumann/global/antipodal/Polarize.lean` to an arbitrary dimension,
Lipschitz bound and integrable radial weight. For the penalties we pair the two
values on each reflection orbit and use monotonicity of the squared hinge.
-/

noncomputable section

namespace Weighted

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology NNReal

variable {m : ℕ} {K : ℝ≥0} {w f : Space m → ℝ}

private theorem angular_lip (hf : LipschitzWith K f) (R : Space m ≃ₗᵢ[ℝ] Space m) :
    LipschitzWith K (f ∘ R) := by
  simpa only [mul_one] using hf.comp R.lipschitzWith

private theorem energy_isometry (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (R : Space m ≃ₗᵢ[ℝ] Space m) :
    energy w (f ∘ R) = energy w f := by
  unfold energy
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun x => w x * ‖fderiv ℝ f x‖ ^ 2))
  apply integral_congr_ae
  filter_upwards with x
  have hd : fderiv ℝ (f ∘ R) x = (fderiv ℝ f (R x)).comp (R : Space m →L[ℝ] Space m) :=
    R.toContinuousLinearEquiv.comp_right_fderiv
  rw [hd, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hw _ _ (R.norm_map x)]

section Matching

variable {g p q : Space m → ℝ}

private theorem pair_increment {x : Space m} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x)
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y)) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      (t • (f y - f x)) ^ 2 + (t • (g y - g x)) ^ 2 =
      (t • (p y - p x)) ^ 2 + (t • (q y - q x)) ^ 2 := by
  have compatible {a b : Space m → ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
      ∀ᶠ y in 𝓝 x, a y = b y → a x = b x := by
    rcases eq_or_ne (a x) (b x) with h | h
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(ha.ne_iff_eventually_ne hb).mp h] with y hy
      exact fun h' => (hy h').elim
  filter_upwards [compatible hf hp, compatible hg hq, compatible hf hq, compatible hg hp]
    with y ha hb hc hd
  intro t
  rcases hm y with h | h
  · rw [h.1, h.2, ha h.1, hb h.2]
  · rw [h.1, h.2, hc h.1, hd h.2, add_comm]

private theorem pair_norm
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y))
    {x : Space m} (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (dp : DifferentiableAt ℝ p x) (dq : DifferentiableAt ℝ q x) :
    ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 = ‖fderiv ℝ p x‖ ^ 2 + ‖fderiv ℝ q x‖ ^ 2 := by
  let δ := EuclideanSpace.basisFun (Fin m) ℝ
  have hs (u : Space m → ℝ) : ∑ i, (fderiv ℝ u x (δ i)) ^ 2 = ‖fderiv ℝ u x‖ ^ 2 := by
    simpa only [inner_gradient_left, show ‖gradient u x‖ = ‖fderiv ℝ u x‖ by
      rw [gradient, LinearIsometryEquiv.norm_map]] using δ.sum_sq_inner_left (gradient u x)
  rw [← hs, ← hs g, ← hs p, ← hs q, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd {u : Space m → ℝ} (hu : DifferentiableAt ℝ u x) :=
    (hu.hasFDerivAt.hasLineDerivAt (δ i)).tendsto_slope_zero.pow 2
  have ht : Tendsto (fun t : ℝ => x + t • δ i) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (show Continuous (fun t : ℝ => x + t • δ i) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
  apply tendsto_nhds_unique_of_eventuallyEq ((hd df).add (hd dg)) ((hd dp).add (hd dq))
  have h := pair_increment df.continuousAt dg.continuousAt dp.continuousAt dq.continuousAt hm
  filter_upwards [ht.eventually h] with t ht'
  exact ht' t⁻¹

private theorem pair_energy (hi : Integrable w) (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (hp : LipschitzWith K p) (hq : LipschitzWith K q)
    (hm : ∀ y, (f y = p y ∧ g y = q y) ∨ (f y = q y ∧ g y = p y)) :
    energy w f + energy w g = energy w p + energy w q := by
  unfold energy
  rw [← integral_add (energy_int hi hf) (energy_int hi hg),
    ← integral_add (energy_int hi hp) (energy_int hi hq)]
  apply integral_congr_ae
  filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt,
    hp.ae_differentiableAt, hq.ae_differentiableAt] with x df dg dp dq
  rw [← mul_add, ← mul_add,
    pair_norm hm df dg dp dq]

end Matching

/-- Linear reflection in the plane through the origin with normal n. -/
def mirror (n : Space m) : Space m ≃ₗᵢ[ℝ] Space m :=
  (Submodule.span ℝ {n})ᗮ.reflection

theorem mirror_square (n x : Space m) : mirror n (mirror n x) = x :=
  Submodule.reflection_reflection _ _

theorem mirror_inner (n x : Space m) : ⟪mirror n x, n⟫_ℝ = -⟪x, n⟫_ℝ := by
  unfold mirror
  rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right]

private theorem mirror_plane {n x : Space m} (hx : ⟪x, n⟫_ℝ = 0) : mirror n x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx)

/-- Sort the two values on each orbit, putting the larger on the positive side. -/
def polarize (n : Space m) (f : Space m → ℝ) (x : Space m) : ℝ :=
  if 0 ≤ ⟪x, n⟫_ℝ then max (f x) (f (mirror n x)) else min (f x) (f (mirror n x))

theorem polarize_pos {n x : Space m} (hx : 0 ≤ ⟪x, n⟫_ℝ) :
    polarize n f x = max (f x) (f (mirror n x)) := ite_eq_left hx

theorem polarize_neg {n x : Space m} (hx : ⟪x, n⟫_ℝ ≤ 0) :
    polarize n f x = min (f x) (f (mirror n x)) := by
  rcases hx.eq_or_lt with h | h
  · rw [polarize_pos h.ge, mirror_plane h, max_self, min_self]
  · exact ite_eq_right (not_le.mpr h)

/-- The two prescriptions agree on the plane. A segment crossing the
plane can therefore be split without increasing its Lipschitz constant. -/
theorem polarize_lip (hf : LipschitzWith K f) (n : Space m) :
    LipschitzWith K (polarize n f) := by
  have hu := hf.max (angular_lip hf (mirror n))
  have hl := hf.min (angular_lip hf (mirror n))
  rw [max_self] at hu hl
  have h₁ (x y : Space m) (hx : 0 ≤ ⟪x, n⟫_ℝ) (hy : 0 ≤ ⟪y, n⟫_ℝ) :
      dist (polarize n f x) (polarize n f y) ≤ (K : ℝ) * dist x y := by
    rw [polarize_pos hx, polarize_pos hy]
    simpa only [Function.comp_apply] using hu.dist_le_mul x y
  have h₂ (x y : Space m) (hx : ⟪x, n⟫_ℝ ≤ 0) (hy : ⟪y, n⟫_ℝ ≤ 0) :
      dist (polarize n f x) (polarize n f y) ≤ (K : ℝ) * dist x y := by
    rw [polarize_neg hx, polarize_neg hy]
    simpa only [Function.comp_apply] using hl.dist_le_mul x y
  have h₃ (x y : Space m) (hx : ⟪x, n⟫_ℝ ≤ 0) (hy : 0 ≤ ⟪y, n⟫_ℝ) :
      dist (polarize n f x) (polarize n f y) ≤ (K : ℝ) * dist x y := by
    obtain ⟨z, hz, hp⟩ := (convex_segment x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) (f := fun u => ⟪u, n⟫_ℝ)
      (by fun_prop) (show 0 ∈ Icc ⟪x, n⟫_ℝ ⟪y, n⟫_ℝ from ⟨hx, hy⟩)
    exact (dist_triangle _ (polarize n f z) _).trans
      ((add_le_add (h₂ x z hx hp.le) (h₁ z y hp.ge hy)).trans_eq (by
        rw [← mul_add, dist_add_dist_of_mem_segment hz]))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total ⟪x, n⟫_ℝ 0 with hx | hx <;> rcases le_total ⟪y, n⟫_ℝ 0 with hy | hy
  · exact h₂ x y hx hy
  · exact h₃ x y hx hy
  · rw [dist_comm, dist_comm x]
    exact h₃ y x hy hx
  · exact h₁ x y hx hy

theorem polarize_pair (n : Space m) (f : Space m → ℝ) (x : Space m) :
    (polarize n f x = f x ∧ polarize n f (mirror n x) = f (mirror n x)) ∨
    (polarize n f x = f (mirror n x) ∧ polarize n f (mirror n x) = f x) := by
  rcases le_total 0 ⟪x, n⟫_ℝ with hx | hx
  · rw [polarize_pos hx, polarize_neg (show ⟪mirror n x, n⟫_ℝ ≤ 0 by
      rw [mirror_inner]; exact neg_nonpos.mpr hx), mirror_square]
    rcases le_total (f x) (f (mirror n x)) with h | h
    · exact Or.inr ⟨max_eq_right h, min_eq_right h⟩
    · exact Or.inl ⟨max_eq_left h, min_eq_left h⟩
  · rw [polarize_neg hx, polarize_pos (show 0 ≤ ⟪mirror n x, n⟫_ℝ by
      rw [mirror_inner]; exact neg_nonneg.mpr hx), mirror_square]
    rcases le_total (f x) (f (mirror n x)) with h | h
    · exact Or.inl ⟨min_eq_left h, max_eq_left h⟩
    · exact Or.inr ⟨min_eq_right h, max_eq_right h⟩

theorem polarize_energy (hi : Integrable w) (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (hf : LipschitzWith K f) (n : Space m) : energy w (polarize n f) = energy w f := by
  have hg := polarize_lip hf n
  have h := pair_energy hi hg (angular_lip hg (mirror n)) hf (angular_lip hf (mirror n))
    (polarize_pair n f)
  rw [energy_isometry hw, energy_isometry hw] at h
  linarith only [h]

variable {n p x e : Space m} {L d : ℝ → ℝ} {B : ℝ}

private theorem loss_isometry (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (R : Space m ≃ₗᵢ[ℝ] Space m) (p : Space m) (L : ℝ → ℝ) (f : Space m → ℝ) :
    loss w L p (f ∘ R) = loss w L (R p) f := by
  unfold loss
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun x => w x * max (L ‖x - R p‖ - f x) 0 ^ 2))
  apply integral_congr_ae
  filter_upwards with x
  rw [← map_sub, R.norm_map, hw _ _ (R.norm_map x), Function.comp_apply]

theorem mirror_dist (hp : 0 ≤ ⟪p, n⟫_ℝ) (hx : 0 ≤ ⟪x, n⟫_ℝ) :
    ‖x - p‖ ≤ ‖mirror n x - p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, (mirror n).norm_map]
  have hr : ⟪mirror n x, p⟫_ℝ ≤ ⟪x, p⟫_ℝ := by
    unfold mirror
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      inner_neg_left, inner_sub_left, two_smul, inner_add_left, real_inner_smul_left,
      real_inner_comm x n, real_inner_comm p n] at *
    change -(⟪x, n⟫_ℝ / ‖n‖ ^ 2 * ⟪p, n⟫_ℝ +
      ⟪x, n⟫_ℝ / ‖n‖ ^ 2 * ⟪p, n⟫_ℝ - ⟪x, p⟫_ℝ) ≤ ⟪x, p⟫_ℝ
    linarith only [mul_nonneg (div_nonneg hx (sq_nonneg ‖n‖)) hp]
  linarith only [hr]

private theorem mirror_polarize_neg (n : Space m) (f : Space m → ℝ) :
    (-polarize n f) ∘ mirror n = polarize n (-f) := by
  funext x
  simp only [Function.comp_apply, Pi.neg_apply]
  rcases le_total 0 ⟪x, n⟫_ℝ with hx | hx
  · rw [polarize_pos hx, polarize_neg (show ⟪mirror n x, n⟫_ℝ ≤ 0 by
      rw [mirror_inner]; exact neg_nonpos.mpr hx), mirror_square]
    simp only [Pi.neg_apply]
    grind
  · rw [polarize_neg hx, polarize_pos (show 0 ≤ ⟪mirror n x, n⟫_ℝ by
      rw [mirror_inner]; exact neg_nonneg.mpr hx), mirror_square]
    simp only [Pi.neg_apply]
    grind

private theorem polarize_loss_pair (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (hw₀ : ∀ x, 0 ≤ w x) (hL : Antitone L) (hp : 0 ≤ ⟪p, n⟫_ℝ)
    (f : Space m → ℝ) (x : Space m) :
    let F := fun (g : Space m → ℝ) z => w z * max (L ‖z - p‖ - g z) 0 ^ 2
    F (polarize n f) x + F (polarize n f) (mirror n x) ≤ F f x + F f (mirror n x) := by
  intro F
  have h (z : Space m) (hz : 0 ≤ ⟪z, n⟫_ℝ) :
      F (polarize n f) z + F (polarize n f) (mirror n z) ≤ F f z + F f (mirror n z) := by
    unfold F
    rw [polarize_pos hz, polarize_neg (show ⟪mirror n z, n⟫_ℝ ≤ 0 by
      rw [mirror_inner]; exact neg_nonpos.mpr hz), mirror_square]
    rcases le_total (f (mirror n z)) (f z) with h | h
    · rw [max_eq_left h, min_eq_left h]
    rw [max_eq_right h, min_eq_right h, hw _ _ ((mirror n).norm_map z), ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw₀ z)
    linarith only [hinge_antitone (hL (mirror_dist hp hz)) h]
  rcases le_total 0 ⟪x, n⟫_ℝ with hx | hx
  · exact h x hx
  · have hy := h (mirror n x) (by rw [mirror_inner]; exact neg_nonneg.mpr hx)
    rw [mirror_square, add_comm, add_comm (F f _)] at hy
    exact hy

private theorem polarize_loss (hi : Integrable w) (hb : ∀ x, B ≤ ‖x‖ → w x = 0)
    (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y) (hw₀ : ∀ x, 0 ≤ w x)
    (hL : Antitone L) (hL' : Continuous L) (hf : LipschitzWith K f) (hp : 0 ≤ ⟪p, n⟫_ℝ) :
    loss w L p (polarize n f) ≤ loss w L p f := by
  obtain ⟨hj, h₁⟩ := double_integral (mirror n) 0 _
    (loss_integrable hi hb hL' (polarize_lip hf n).continuous p)
  obtain ⟨hk, h₂⟩ := double_integral (mirror n) 0 _ (loss_integrable hi hb hL' hf.continuous p)
  simp only [zero_add] at hj hk h₁ h₂
  have h := integral_mono hj hk (fun x => polarize_loss_pair hw hw₀ hL hp f x)
  rw [h₁, h₂] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

/-- Putting the two centers on opposite rays preserves the Lipschitz bound and weighted
Dirichlet energy. Both squared obstacle penalties decrease weakly, separately.
Every new function value is attained by the original function. -/
theorem angular_polarization (hi : Integrable w) (hb : ∀ x, B ≤ ‖x‖ → w x = 0)
    (hw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y) (hw₀ : ∀ x, 0 ≤ w x)
    (hL : Antitone L) (hL' : Continuous L) (hd : Monotone d) (hd' : Continuous d)
    (he : ‖e‖ = 1) (hf : LipschitzWith K f) (p q : Space m) :
    ∃ g : Space m → ℝ, LipschitzWith K g ∧ energy w g = energy w f ∧
      loss w L (‖p‖ • e) g ≤ loss w L p f ∧
      loss w (fun a => -d a) ((-‖q‖) • e) (fun x => -g x) ≤
        loss w (fun a => -d a) q (fun x => -f x) ∧ ∀ x, ∃ y, g x = f y := by
  let R := mirror (p - ‖p‖ • e)
  let y := R q
  let a := (-‖q‖) • e
  let n := y - a
  have hR : R p = ‖p‖ • e := Submodule.reflection_sub (by simp [norm_smul, he])
  have hp : R (‖p‖ • e) = p := by rw [← hR]; exact mirror_square _ _
  have hq : R y = q := mirror_square _ _
  have hy : ‖y‖ = ‖q‖ := R.norm_map q
  have ha : mirror n y = a := Submodule.reflection_sub (by simp [a, hy, norm_smul, he])
  have hn : 0 ≤ ⟪e, n⟫_ℝ := by
    have hh := (abs_le.mp (abs_real_inner_le_norm e y)).1
    rw [he, hy, one_mul] at hh
    unfold n a
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact sub_nonneg.mpr hh
  have hv : 0 ≤ ⟪‖p‖ • e, n⟫_ℝ := by
    rw [real_inner_smul_left]
    exact mul_nonneg (norm_nonneg _) hn
  have hu : 0 ≤ ⟪y, n⟫_ℝ := by
    rw [show y = mirror n a by rw [← ha]; exact (mirror_square _ _).symm, mirror_inner]
    unfold a
    rw [real_inner_smul_left]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) hn)
  have hF := angular_lip hf R
  refine ⟨polarize n (f ∘ R), polarize_lip hF n, ?_, ?_, ?_, ?_⟩
  · exact (polarize_energy hi hw hF n).trans (energy_isometry hw R)
  · refine (polarize_loss hi hb hw hw₀ hL hL' hF hv).trans_eq ?_
    rw [loss_isometry hw, hp]
  · change loss w (-d) a (-polarize n (f ∘ R)) ≤ loss w (-d) q (-f)
    rw [← ha, ← loss_isometry hw, mirror_polarize_neg]
    refine (polarize_loss hi hb hw hw₀ hd.neg hd'.neg hF.neg hu).trans_eq ?_
    change loss w (-d) y ((-f) ∘ R) = _
    rw [loss_isometry hw, hq]
  · intro x
    rcases polarize_pair n (f ∘ R) x with h | h
    · exact ⟨R x, h.1⟩
    · exact ⟨R (mirror n x), h.1⟩

end Weighted
