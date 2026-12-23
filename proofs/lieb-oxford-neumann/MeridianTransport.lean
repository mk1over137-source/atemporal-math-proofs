module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateScore

@[expose] public section

/-!
# Transport of the two plates

The three-dimensional map is a translation on a neighborhood of one
closed plate and fixes the other plate and the exterior of the ball.
For small parameters the inverse is globally Lipschitz by contraction.
-/

open Metric Filter Set
open scoped Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ c σ τ s : ℝ} {e x : V}
namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Radial cutoff decreasing linearly from one to zero across the transition shell. -/
def cutoff (R : ℝ) : ℝ := min 1 (max 0 ((δ + 2*D.width - R) / D.width))

theorem cutoff_inner {R : ℝ} (h : R ≤ δ + D.width) : D.cutoff R = 1 := by
  apply min_eq_left
  exact (le_div_iff₀ D.width_pos |>.mpr (by linarith)).trans (le_max_right _ _)

theorem cutoff_outer {R : ℝ} (h : δ + 2*D.width ≤ R) : D.cutoff R = 0 := by
  unfold cutoff
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) D.width_pos.le)]
  norm_num

theorem cutoff_lip (a b : ℝ) : |D.cutoff a - D.cutoff b| ≤ |a-b| / D.width := by
  have hc (z : ℝ) : LipschitzWith 1 (fun _ : ℝ => z) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]
  have hk : LipschitzWith 1 (fun z : ℝ => min 1 (max 0 z)) := by
    simpa only [id_eq,max_self] using (hc 1).min ((hc 0).max LipschitzWith.id)
  have hl := hk.dist_le_mul ((δ + 2*D.width - a) / D.width) ((δ + 2*D.width - b) / D.width)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
  apply hl.trans_eq
  rw [← sub_div,abs_div,abs_of_pos D.width_pos,sub_sub_sub_cancel_left,abs_sub_comm]

/-- Axial displacement scaled by the cutoff around the moving center. -/
def slide (e : V) (c σ τ : ℝ) (x : V) : V :=
  (τ * σ * D.cutoff (dist x (c • e))) • e

/-- Map taking each point to its position after the axial displacement. -/
def transport (e : V) (c σ τ : ℝ) (x : V) : V := x + D.slide e c σ τ x

/-- Function transported by composition with the chosen inverse of the slide map. -/
def moved (e : V) (c σ τ : ℝ) (f : V → ℝ) : V → ℝ :=
  f ∘ Function.invFun (D.transport e c σ τ)

theorem slide_control (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (c : ℝ) (x y : V) :
    dist (D.slide e c σ τ x) (D.slide e c σ τ y) ≤ dist x y / 2 := by
  unfold slide
  rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,← mul_sub,
    abs_mul,abs_mul,hs,mul_one]
  have hw := D.width_pos
  calc
    _ ≤ D.width / 2 * (dist x y / D.width) :=
      mul_le_mul hτ ((D.cutoff_lip _ _).trans
        (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hw.le)) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem transport_lip (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (c : ℝ) : LipschitzWith 2 (D.transport e c σ τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_add_add_le x _ y _).trans
  norm_num
  linarith [D.slide_control he hs hτ c x y,dist_nonneg (x := x) (y := y)]

theorem transport_lower (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (c : ℝ) (x y : V) :
    dist x y ≤ 2 * dist (D.transport e c σ τ x) (D.transport e c σ τ y) := by
  have h := dist_sub_sub_le (D.transport e c σ τ x) (D.slide e c σ τ x)
    (D.transport e c σ τ y) (D.slide e c σ τ y)
  simp only [transport,add_sub_cancel_right] at h ⊢
  linarith [D.slide_control he hs hτ c x y]

theorem transport_bijective (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (c : ℝ) : Function.Bijective (D.transport e c σ τ) := by
  constructor
  · intro x y h
    have hu := D.transport_lower he hs hτ c x y
    rw [h,dist_self,mul_zero] at hu
    exact dist_le_zero.mp hu
  · intro z
    let F := fun y => z - D.slide e c σ τ y
    have hc : ContractingWith (1/2) F := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      unfold F
      rw [dist_sub_left]
      norm_num
      linarith [D.slide_control he hs hτ c x y]
    refine ⟨ContractingWith.fixedPoint F hc,?_⟩
    have hi : z - D.slide e c σ τ (ContractingWith.fixedPoint F hc) =
        ContractingWith.fixedPoint F hc := hc.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp hi).symm

theorem transport_inv_lip (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (c : ℝ) : LipschitzWith 2 (Function.invFun (D.transport e c σ τ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (D.transport_lower he hs hτ c _ _).trans_eq ?_
  have hr := Function.rightInverse_invFun (D.transport_bijective he hs hτ c).2
  rw [hr x,hr y]
  norm_num


theorem transport_center (e : V) (σ τ : ℝ) (hx : x ∈ closedBall (c • e) δ) :
    D.transport e c σ τ x = x + (τ * σ) • e := by
  have hl := mem_closedBall.mp hx
  unfold transport slide
  rw [D.cutoff_inner (by linarith [D.width_pos]),mul_one]

theorem transport_fixed (e : V) (σ τ : ℝ)
    (hx : δ + 2 * D.width ≤ dist x (c • e)) : D.transport e c σ τ x = x := by
  unfold transport slide
  rw [D.cutoff_outer hx,mul_zero,zero_smul,add_zero]

private theorem shell_end :
    r + (δ+2*D.width) < B ∧ t + (δ+2*D.width) < B ∧ (δ+2*D.width) + δ < r+t :=
  (D.radius_bounds (R := δ+2*D.width) ⟨by linarith [D.width_pos],le_rfl⟩).2.2

theorem transport_outside (he : ‖e‖ = 1) (hc : c = r ∨ c = -t)
    (σ τ : ℝ) (hx : B ≤ ‖x‖) : D.transport e c σ τ x = x := by
  apply D.transport_fixed
  have hl := dist_triangle x (c • e) 0
  rw [dist_zero_right,dist_zero_right,norm_smul,he,mul_one] at hl
  rcases hc with h|h <;> subst c
  · rw [Real.norm_of_nonneg D.hr] at hl
    linarith [D.shell_end.1]
  · rw [norm_neg,Real.norm_of_nonneg D.ht] at hl
    linarith [D.shell_end.2.1]

theorem transport_ball (he : ‖e‖ = 1) (hc : c = r ∨ c = -t)
    (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2) :
    (D.transport e c σ τ) '' ball (0 : V) B = ball (0 : V) B := by
  obtain ⟨hi,ho⟩ := D.transport_bijective he hs hτ c
  ext z
  constructor
  · rintro ⟨y,hy,hyz⟩
    by_contra hz
    have hf := D.transport_outside he hc σ τ (le_of_not_gt (mt mem_ball_zero_iff.mpr hz))
    exact hz ((hi (hyz.trans hf.symm)) ▸ hy)
  · intro hz
    obtain ⟨y,hy⟩ := ho z
    refine ⟨y,?_,hy⟩
    by_contra h
    have hf := D.transport_outside he hc σ τ (le_of_not_gt (mt mem_ball_zero_iff.mpr h))
    exact h ((hy.symm.trans hf) ▸ hz)

private theorem remote_plate {d : ℝ} (he : ‖e‖ = 1) (hc : |d-c| = r+t)
    (hx : x ∈ closedBall (d • e) δ) : δ + 2*D.width ≤ dist x (c • e) := by
  have hl := dist_triangle (d • e) x (c • e)
  rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,hc,
    dist_comm (d • e)] at hl
  linarith [D.shell_end.2.2,mem_closedBall.mp hx]

variable {f : V → ℝ} {a : ℝ}

theorem moved_shift (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (hf : ∀ z ∈ closedBall (c • e) δ, f z = a) :
    ∀ z ∈ closedBall ((c+τ*σ) • e) δ, D.moved e c σ τ f z = a := by
  intro z hz
  let y := z - (τ*σ) • e
  have hy : y ∈ closedBall (c • e) δ := by
    rw [mem_closedBall,dist_eq_norm,show y - c • e = z - (c + τ*σ) • e by unfold y; module]
    rwa [mem_closedBall,dist_eq_norm] at hz
  have ht : D.transport e c σ τ y = z := by
    rw [D.transport_center e σ τ hy]
    exact sub_add_cancel ..
  have hi := Function.leftInverse_invFun (D.transport_bijective he hs hτ c).1
  unfold moved
  rw [Function.comp_apply,← ht,hi]
  exact hf _ hy

theorem moved_other {d : ℝ} (he : ‖e‖ = 1) (hs : |σ| = 1) (hτ : |τ| ≤ D.width / 2)
    (hc : |d-c| = r+t) (hf : ∀ z ∈ closedBall (d • e) δ, f z = a) :
    ∀ z ∈ closedBall (d • e) δ, D.moved e c σ τ f z = a := by
  intro z hz
  have ht := D.transport_fixed e σ τ (D.remote_plate he hc hz)
  have hi := Function.leftInverse_invFun (D.transport_bijective he hs hτ c).1 z
  rw [ht] at hi
  unfold moved
  rw [Function.comp_apply,hi]
  exact hf _ hz


private theorem small_shift : ∀ᶠ τ in 𝓝[>] (0:ℝ), |τ| ≤ D.width / 2 := by
  have hl : Tendsto (fun τ : ℝ => |τ|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ))).abs)
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos D.width_pos))] with τ hτ using hτ.le

theorem move_upper (he : ‖e‖ = 1) {L : ℝ≥0} {f : V → ℝ} (hf : LipschitzWith L f)
    (hv : ∀ z, f z ∈ Icc δ (s-δ))
    (hp : ∀ z ∈ closedBall (r • e) δ, f z = s-δ)
    (hm : ∀ z ∈ closedBall ((-t) • e) δ, f z = δ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ K : ℝ≥0, LipschitzWith K (D.moved e r 1 τ f) ∧
      (∀ z, D.moved e r 1 τ f z ∈ Icc δ (s-δ)) ∧
      (∀ z ∈ closedBall ((r+τ) • e) δ, D.moved e r 1 τ f z = s-δ) ∧
      (∀ z ∈ closedBall ((-t) • e) δ, D.moved e r 1 τ f z = δ) := by
  filter_upwards [D.small_shift] with τ hτ
  have hs : |(1:ℝ)| = 1 := abs_one
  refine ⟨L*2,hf.comp (D.transport_inv_lip he hs hτ r),fun _ => hv _,?_,
    D.moved_other he hs hτ ?_ hm⟩
  · simpa only [mul_one] using D.moved_shift he hs hτ hp
  · rw [show -t-r = -(r+t) by ring,abs_neg,abs_of_nonneg (add_nonneg D.hr D.ht)]

theorem move_lower (he : ‖e‖ = 1) {L : ℝ≥0} {f : V → ℝ} (hf : LipschitzWith L f)
    (hv : ∀ z, f z ∈ Icc δ (s-δ))
    (hp : ∀ z ∈ closedBall (r • e) δ, f z = s-δ)
    (hm : ∀ z ∈ closedBall ((-t) • e) δ, f z = δ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ K : ℝ≥0, LipschitzWith K (D.moved e (-t) (-1) τ f) ∧
      (∀ z, D.moved e (-t) (-1) τ f z ∈ Icc δ (s-δ)) ∧
      (∀ z ∈ closedBall (r • e) δ, D.moved e (-t) (-1) τ f z = s-δ) ∧
      (∀ z ∈ closedBall ((-(t+τ)) • e) δ, D.moved e (-t) (-1) τ f z = δ) := by
  filter_upwards [D.small_shift] with τ hτ
  have hs : |(-1:ℝ)| = 1 := by norm_num
  refine ⟨L*2,hf.comp (D.transport_inv_lip he hs hτ (-t)),fun _ => hv _,
    D.moved_other he hs hτ ?_ hp,?_⟩
  · rw [sub_neg_eq_add,abs_of_nonneg (add_nonneg D.hr D.ht)]
  · simpa only [show -t+τ*(-1) = -(t+τ) by ring] using D.moved_shift he hs hτ hm

end MeridianData
end Neumann
