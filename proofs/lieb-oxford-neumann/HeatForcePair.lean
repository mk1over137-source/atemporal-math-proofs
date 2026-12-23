module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatOrder

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {a c s r t : ℝ} {x y e : V} {w : ℝ → ℝ} {u v : V → ℝ}

/-!
## A weighted pair estimate for translating one obstacle

The norm of the sum gives the lower bound on the sum of the two
translated radii. No formula involves division by a radius.
-/

/-- Sum of squared violations of the lower and upper distance bounds at `x`. -/
def heatObstacle (s r t : ℝ) (e x : V) (a : ℝ) : ℝ :=
  (max 0 (s - ‖x-r • e‖ - a))^2 + (max 0 (a - ‖x+t • e‖))^2

private theorem square_shift (p d b a : ℝ) (ha : |d - b| ≤ a) :
    (max 0 (p-b))^2 ≤ (max 0 (p-d))^2 + 2*max 0 (p-d)*(d-b) + a^2 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  have h : max 0 (p-b) ≤ |max 0 (p-d) + (d-b)| := by
    refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    linarith only [le_max_right (0:ℝ) (p-d)]
  have ht := pow_le_pow_left₀ (le_max_left ..) h 2
  rw [sq_abs] at ht
  linarith only [ht,hsq]

private theorem cone_pair_scalar {p q d b k W Z a : ℝ}
    (hb : |d - b| ≤ a) (hk : |d - k| ≤ a) (hd : 2 * d ≤ b + k) (hdk : d ≤ k)
    (hW : 0 ≤ W) (hZ : W ≤ Z) (hpq : p ≤ q) :
    W*(max 0 (p-b))^2 + Z*(max 0 (q-k))^2 ≤
      W*(max 0 (p-d))^2 + Z*(max 0 (q-d))^2 + (W+Z)*a^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (square_shift p d b a hb) hW
  have h₂ := mul_le_mul_of_nonneg_left (square_shift q d k a hk) (hW.trans hZ)
  have h₃ := mul_le_mul hZ (max_le_max le_rfl (sub_le_sub hpq (le_refl d)))
    (le_max_left ..) (hW.trans hZ)
  have h₄ := mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hdk)
  have h₅ := mul_nonneg (mul_nonneg hW (le_max_left (0:ℝ) (p-d))) (sub_nonneg.mpr hd)
  linarith only [h₁,h₂,h₄,h₅]

private theorem force_reflection (he : ‖e‖ = 1) (x : V) :
    ⟪(ℝ ∙ e)ᗮ.reflection x,e⟫_ℝ = -⟪x,e⟫_ℝ := by
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    inner_neg_left,inner_sub_left,two_smul,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  change -(⟪e,x⟫_ℝ / ‖e‖^2 * ‖e‖^2 + ⟪e,x⟫_ℝ / ‖e‖^2 * ‖e‖^2 - ⟪x,e⟫_ℝ) = _
  rw [he,real_inner_comm x e]
  ring

private theorem cone_pair_geom (he : ‖e‖ = 1) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hxy : ‖x‖ = ‖y‖)
    (hh : ⟪y, e⟫_ℝ = -⟪x, e⟫_ℝ) (hz : 0 ≤ ⟪x, e⟫_ℝ)
    (hw : ∀ z : V, 0 ≤ w ‖z‖) (hm : AntitoneOn w (Ici 0))
    (hv : ∀ p q : V, ‖p-c • e‖ = ‖q-c • e‖ → ⟪q,e⟫_ℝ ≤ ⟪p,e⟫_ℝ → v p ≤ v q) :
    let F := fun (r : ℝ) z => w ‖z‖ * (max 0 (v z - ‖z-r • e‖))^2
    let X := c • e+x
    let Y := c • e+y
    F (c+a) X + F (c+a) Y ≤ F c X + F c Y + (w ‖X‖ + w ‖Y‖)*a^2 := by
  have hX : ‖c • e+y‖ ≤ ‖c • e+x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm y e,real_inner_comm x e,hh,hxy]
    linarith only [mul_nonneg hc hz]
  have hv' := hv (c • e+x) (c • e+y)
    (by simpa only [add_sub_cancel_left] using hxy)
    (by rw [inner_add_left,inner_add_left,hh]; linarith only [hz])
  have hx (z : V) : |‖z‖-‖z-a • e‖| ≤ a := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_cancel,norm_smul,he,mul_one,Real.norm_of_nonneg ha]
  have hsum : 2*‖x‖ ≤ ‖x-a • e‖ + ‖y-a • e‖ := by
    have heq : ‖y-a • e‖ = ‖x+a • e‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,hh,hxy]
      ring
    rw [heq]
    have h := norm_add_le (x-a • e) (x+a • e)
    rw [show x-a • e+(x+a • e) = (2:ℝ) • x by module,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at h
    exact h
  have hdk : ‖x‖ ≤ ‖y-a • e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,real_inner_smul_right,hh,hxy]
    linarith only [mul_nonneg ha hz,sq_nonneg ‖a • e‖]
  have hy := hx y
  rw [← hxy] at hy
  have heq (z : V) : c • e+z-(c+a) • e = z-a • e := by module
  dsimp only
  rw [heq,heq,add_sub_cancel_left,add_sub_cancel_left,← hxy]
  exact cone_pair_scalar (hx x) hy hsum hdk (hw _) (hm (norm_nonneg _) (norm_nonneg _) hX) hv'

/-- The paired estimate on opposite sides of the plane through the
initial center, with one quadratic error per weighted sample. -/
theorem heatCone_pair (he : ‖e‖ = 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hw : ∀ z : V, 0 ≤ w ‖z‖) (hm : AntitoneOn w (Ici 0))
    (hv : ∀ p q : V, ‖p-c • e‖ = ‖q-c • e‖ → ⟪q,e⟫_ℝ ≤ ⟪p,e⟫_ℝ → v p ≤ v q)
    (x : V) :
    let F := fun (r : ℝ) z => w ‖z‖ * (max 0 (v z - ‖z-r • e‖))^2
    let X := c • e+x
    let Y := c • e+(ℝ ∙ e)ᗮ.reflection x
    F (c+a) X + F (c+a) Y ≤ F c X + F c Y + (w ‖X‖ + w ‖Y‖)*a^2 := by
  let R := (ℝ ∙ e)ᗮ.reflection
  have hh : ⟪R x,e⟫_ℝ = -⟪x,e⟫_ℝ := force_reflection he x
  rcases le_total 0 ⟪x,e⟫_ℝ with h|h
  · exact cone_pair_geom he ha hc (R.norm_map x).symm hh h hw hm hv
  · have ht : 0 ≤ ⟪R x,e⟫_ℝ := by rw [hh]; exact neg_nonneg.mpr h
    have hp := cone_pair_geom he ha hc (R.norm_map x) (by rw [hh,neg_neg]) ht hw hm hv
    dsimp only at hp ⊢
    unfold R at hp
    linarith only [hp]

end Neumann
