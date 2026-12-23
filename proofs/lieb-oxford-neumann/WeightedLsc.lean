-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEnergy

@[expose] public section

/-!
# Lower semicontinuity of the weighted Dirichlet integral

Adapted from Mohan Kolli's `lieb-oxford-neumann/global/finite-gap/FiniteEnergy.lean`.
Each edge carries the smaller of its two endpoint weights. A radial nonincreasing
weight at the midpoint is at least this large, so subdivision can only increase
the integrated difference energy. No continuity at the boundary is needed.
-/

noncomputable section

namespace Weighted

open Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal

variable {n : ℕ} {K : ℝ≥0} {w u : Space n → ℝ}

private def dyadic (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

private theorem dyadic_double (k : ℕ) : dyadic k = dyadic (k + 1) + dyadic (k + 1) := by
  unfold dyadic
  rw [pow_succ]
  ring

private def edge (w u : Space n → ℝ) (k : ℕ) (i : Fin n) (x : Space n) : ℝ :=
  let y := x + dyadic k • EuclideanSpace.basisFun (Fin n) ℝ i
  min (w x) (w y) * ((u y - u x) / dyadic k) ^ 2

private theorem edge_bound (hw : ∀ x, 0 ≤ w x) (hu : LipschitzWith K u)
    (k : ℕ) (i : Fin n) (x : Space n) : ‖edge w u k i x‖ ≤ w x * (K : ℝ) ^ 2 := by
  let y := x + dyadic k • EuclideanSpace.basisFun (Fin n) ℝ i
  have hp : 0 < dyadic k := by unfold dyadic; positivity
  have h : |(u y - u x) / dyadic k| ≤ K := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    simpa only [y, Real.dist_eq, dist_self_add_left, norm_smul, Real.norm_of_nonneg hp.le,
      OrthonormalBasis.norm_eq_one, mul_one] using hu.dist_le_mul y x
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  unfold edge
  dsimp only
  rw [Real.norm_of_nonneg (mul_nonneg (le_min (hw _) (hw _)) (sq_nonneg _))]
  exact mul_le_mul (min_le_left ..) hs (sq_nonneg _) (hw x)

private theorem edge_integrable (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    (hu : LipschitzWith K u) (k : ℕ) (i : Fin n) : Integrable (edge w u k i) := by
  let v := dyadic k • EuclideanSpace.basisFun (Fin n) ℝ i
  have hc : Continuous (fun x => ((u (x + v) - u x) / dyadic k) ^ 2) := by
    have := hu.continuous
    fun_prop
  refine (hi.mul_const ((K : ℝ) ^ 2)).mono' ?_ (ae_of_all _ (edge_bound hw hu k i))
  exact (hi.inf (hi.comp_add_right v)).1.mul hc.aestronglyMeasurable

/-- The weight at an edge midpoint dominates the smaller endpoint weight. -/
theorem midpoint_weight (hm : ∀ x y, ‖x‖ ≤ ‖y‖ → w y ≤ w x) (x v : Space n) :
    min (w x) (w (x + (v + v))) ≤ w (x + v) := by
  have h := norm_add_le x (x + (v + v))
  rw [show x + (x + (v + v)) = (2 : ℝ) • (x + v) by module, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rcases le_total ‖x‖ ‖x + (v + v)‖ with hx | hx
  · exact min_le_of_right_le (hm _ _ (by linarith))
  · exact min_le_of_left_le (hm _ _ (by linarith))

/-- Bisecting a weighted squared difference with larger weights raises its average. -/
theorem split_square {A B C : ℝ} (hA : 0 ≤ A) (hB : A ≤ B) (hC : A ≤ C)
    (a b c t : ℝ) :
    A * ((c - a) / (t + t)) ^ 2 ≤
      (B * ((b - a) / t) ^ 2 + C * ((c - b) / t) ^ 2) / 2 := by
  have h : ((c - a) / (t + t)) ^ 2 ≤ (((b - a) / t) ^ 2 + ((c - b) / t) ^ 2) / 2 := by
    rw [← two_mul, div_mul_eq_div_div, div_right_comm,
      show (c - a) / t = (b - a) / t + (c - b) / t by rw [← add_div]; ring]
    nlinarith only [sq_nonneg ((b - a) / t - (c - b) / t)]
  refine (mul_le_mul_of_nonneg_left h hA).trans ?_
  rw [← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))) (by norm_num)

private theorem edge_split (hw : ∀ x, 0 ≤ w x) (hm : ∀ x y, ‖x‖ ≤ ‖y‖ → w y ≤ w x)
    (u : Space n → ℝ) (k : ℕ) (i : Fin n) (x : Space n) :
    edge w u k i x ≤ (edge w u (k + 1) i x +
      edge w u (k + 1) i (x + dyadic (k + 1) • EuclideanSpace.basisFun (Fin n) ℝ i)) / 2 := by
  have hw' := midpoint_weight hm x (dyadic (k + 1) • EuclideanSpace.basisFun (Fin n) ℝ i)
  dsimp only [edge]
  rw [dyadic_double k, add_smul, add_assoc x]
  exact split_square (le_min (hw _) (hw _)) (le_min (min_le_left ..) hw')
    (le_min hw' (min_le_right ..)) _ _ _ _

private def mesh (w u : Space n → ℝ) (k : ℕ) : ℝ :=
  ∫ x, ∑ i, edge w u k i x

private theorem mesh_mono (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ x y, ‖x‖ ≤ ‖y‖ → w y ≤ w x) (hu : LipschitzWith K u) :
    Monotone (mesh w u) := by
  have he (k : ℕ) : mesh w u k = ∑ i, ∫ x, edge w u k i x :=
    integral_finsetSum Finset.univ fun i _ => edge_integrable hi hw hu k i
  apply monotone_nat_of_le_succ
  intro k
  rw [he, he]
  apply Finset.sum_le_sum
  intro i _
  let v := dyadic (k + 1) • EuclideanSpace.basisFun (Fin n) ℝ i
  have h := edge_integrable hi hw hu (k + 1) i
  have hr := h.comp_add_right v
  have hl := integral_mono (edge_integrable hi hw hu k i) ((h.add hr).div_const 2)
    (edge_split hw hm u k i)
  rw [integral_div, integral_add' h hr, integral_add_right_eq_self, add_self_div_two] at hl
  exact hl

/-- Both varying the test function and refining the mesh admit the same majorant. -/
private theorem mesh_dominated (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    {g : ℕ → Space n → ℝ} (hg : ∀ j, LipschitzWith K (g j))
    (k : ℕ → ℕ) {f : Space n → ℝ}
    (ht : ∀ᵐ x, Tendsto (fun j => ∑ i, edge w (g j) (k j) i x) atTop (𝓝 (f x))) :
    Tendsto (fun j => mesh w (g j) (k j)) atTop (𝓝 (∫ x, f x)) := by
  unfold mesh
  refine tendsto_integral_of_dominated_convergence
    (fun x => ∑ _ : Fin n, w x * (K : ℝ) ^ 2) ?_
    (integrable_finsetSum Finset.univ fun _ _ => hi.mul_const _) ?_ ht
  · intro j
    exact (integrable_finsetSum Finset.univ fun i _ =>
      edge_integrable hi hw (hg j) (k j) i).aestronglyMeasurable
  · intro j
    filter_upwards with x
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => edge_bound hw (hg j) (k j) i x)

private theorem mesh_pointwise (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    {g : ℕ → Space n → ℝ} (hg : ∀ j, LipschitzWith K (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x))) (k : ℕ) :
    Tendsto (fun j => mesh w (g j) k) atTop (𝓝 (mesh w u k)) := by
  refine mesh_dominated hi hw hg (fun _ => k) ?_
  filter_upwards with x
  apply tendsto_finsetSum
  intro i _
  dsimp only [edge]
  exact Tendsto.const_mul _ ((((ht _).sub (ht _)).div_const _).pow 2)

private theorem edge_tendsto (hw : ∀ x, 0 ≤ w x) {x : Space n}
    (hc : ContinuousAt w x ∨ w x = 0) (hd : DifferentiableAt ℝ u x) (i : Fin n) :
    Tendsto (fun k => edge w u k i x) atTop
      (𝓝 (w x * (fderiv ℝ u x (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2)) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have hs : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm : Tendsto (fun k => min (w x) (w (x + dyadic k • e))) atTop (𝓝 (w x)) := by
    rcases hc with hc | hc
    · have hv : Tendsto (fun k => x + dyadic k • e) atTop (𝓝 x) := by
        simpa using (hs.smul_const e).const_add x
      simpa only [min_self, Function.comp_def] using
        (tendsto_const_nhds (x := w x)).min (hc.tendsto.comp hv)
    · simp only [hc, min_eq_left (hw _)]
      exact tendsto_const_nhds
  have hs' : Tendsto dyadic atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun k => ?_⟩
    exact (show 0 < dyadic k by unfold dyadic; positivity).ne'
  have h := (hd.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero.comp hs'
  simpa only [edge, e, Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hm.mul (h.pow 2)

private theorem mesh_tendsto (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, ContinuousAt w x ∨ w x = 0) (hu : LipschitzWith K u) :
    Tendsto (mesh w u) atTop (𝓝 (energy w u)) := by
  refine mesh_dominated hi hw (g := fun _ => u) (fun _ => hu) id ?_
  filter_upwards [hu.ae_differentiableAt (μ := volume)] with x hd
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he : ∑ i, (fderiv ℝ u x (b i)) ^ 2 = ‖fderiv ℝ u x‖ ^ 2 := by
    simpa only [inner_gradient_left, show ‖gradient u x‖ = ‖fderiv ℝ u x‖ by
      rw [gradient, LinearIsometryEquiv.norm_map]] using b.sum_sq_inner_left (gradient u x)
  rw [← he, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => edge_tendsto hw (hc x) hd i

/-- A uniform upper bound on the weighted energies of equi-Lipschitz functions
passes to their pointwise limit. The radial weight may jump to zero on the sphere. -/
theorem energy_lsc {B C : ℝ} {g : ℕ → Space n → ℝ}
    (hi : Integrable w) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ x y, ‖x‖ ≤ ‖y‖ → w y ≤ w x) (hb : ∀ x, B ≤ ‖x‖ → w x = 0)
    (hc : ∀ x, ‖x‖ < B → ContinuousAt w x) (hg : ∀ j, LipschitzWith K (g j))
    (hu : LipschitzWith K u) (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x)))
    (he : ∀ j, energy w (g j) ≤ C) : energy w u ≤ C := by
  have hc' (x) : ContinuousAt w x ∨ w x = 0 :=
    (lt_or_ge ‖x‖ B).imp (hc x) (hb x)
  apply le_of_tendsto (mesh_tendsto hi hw hc' hu)
  filter_upwards with k
  apply le_of_tendsto (mesh_pointwise hi hw hg ht k)
  filter_upwards with j
  exact ((mesh_mono hi hw hm (hg j)).ge_of_tendsto
    (mesh_tendsto hi hw hc' (hg j)) k).trans (he j)

end Weighted
