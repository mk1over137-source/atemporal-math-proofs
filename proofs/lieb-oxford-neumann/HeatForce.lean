module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatForcePair

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {a c s r t : ℝ} {x y e : V} {w : ℝ → ℝ} {u v : V → ℝ}

private theorem paired_force_integral (R : V ≃ₗᵢ[ℝ] V) (p : V)
    (f : V → ℝ) (hf : Integrable f) :
    Integrable (fun x : V => f (p+x) + f (p+R x)) ∧
    (∫ x : V, (f (p+x) + f (p+R x))) = 2 * ∫ x, f x := by
  have h := measurePreserving_add_left volume p
  have h1 : Integrable (fun x => f (p+x)) := (h.integrable_comp hf.1).mpr hf
  have h2 : Integrable (fun x => f (p+R x)) :=
    (R.measurePreserving.integrable_comp h1.1).mpr h1
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2, R.measurePreserving.integral_comp
      R.toHomeomorph.measurableEmbedding (fun x => f (p+x)), integral_add_left_eq_self,two_mul]

private theorem weighted_cone_int (c : ℝ) (e : V) (hw : ∀ z : V, 0 ≤ w ‖z‖)
    (hi : Integrable (fun z : V => w ‖z‖))
    (hv : Continuous v) (hb : ∀ x, v x ∈ Icc 0 s) :
    Integrable (fun z : V => w ‖z‖ * (max 0 (v z - ‖z-c • e‖))^2) := by
  have hm : Continuous (fun z : V => (max 0 (v z - ‖z-c • e‖))^2) := by fun_prop
  refine (hi.mul_const (s^2)).mono' (hi.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (hw z) (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (hw z)
  exact pow_le_pow_left₀ (le_max_left ..) (max_le ((hb z).1.trans (hb z).2)
    ((sub_le_self _ (norm_nonneg _)).trans (hb z).2)) 2

/-- Translate a single cone in the outward direction. Its value can
increase only to second order after integration against a radial weight. -/
theorem heatCone_move (he : ‖e‖ = 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hw : ∀ z : V, 0 ≤ w ‖z‖) (hm : AntitoneOn w (Ici 0))
    (hi : Integrable (fun z : V => w ‖z‖))
    (hu : Continuous v) (hb : ∀ x, v x ∈ Icc 0 s)
    (hv : ∀ p q : V, ‖p-c • e‖ = ‖q-c • e‖ → ⟪q,e⟫_ℝ ≤ ⟪p,e⟫_ℝ → v p ≤ v q) :
    (∫ z : V, w ‖z‖ * (max 0 (v z - ‖z-(c+a) • e‖))^2) ≤
      (∫ z : V, w ‖z‖ * (max 0 (v z - ‖z-c • e‖))^2) + a^2 * ∫ z : V, w ‖z‖ := by
  let F := fun (r : ℝ) z => w ‖z‖ * (max 0 (v z - ‖z-r • e‖))^2
  let R := (ℝ ∙ e)ᗮ.reflection
  let p := c • e
  obtain ⟨h1,ha1⟩ := paired_force_integral R p (F (c+a)) (weighted_cone_int _ _ hw hi hu hb)
  obtain ⟨h2,ha2⟩ := paired_force_integral R p (F c) (weighted_cone_int _ _ hw hi hu hb)
  obtain ⟨h3,ha3⟩ := paired_force_integral R p (fun z => w ‖z‖) hi
  have h := integral_mono h1 (h2.add (h3.mul_const (a^2)))
    (fun x => heatCone_pair he ha hc hw hm hv x)
  simp only [Pi.add_apply] at h
  rw [integral_add h2 (h3.mul_const (a^2)), integral_mul_const,ha1,ha2,ha3] at h
  unfold F at h
  linarith only [h]

private theorem range_flip (hb : ∀ x, u x ∈ Icc 0 s) (x : V) :
    s-u x ∈ Icc 0 s :=
  ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩

theorem heatObstacle_split (r t : ℝ) (e : V) (hw : ∀ z : V, 0 ≤ w ‖z‖)
    (hi : Integrable (fun z : V => w ‖z‖))
    (hu : Continuous u) (hb : ∀ x, u x ∈ Icc 0 s) :
    Integrable (fun z : V => w ‖z‖ * heatObstacle s r t e z (u z)) ∧
    (∫ z : V, w ‖z‖ * heatObstacle s r t e z (u z)) =
      (∫ z : V, w ‖z‖ * (max 0 (s-u z - ‖z-r • e‖))^2) +
      (∫ z : V, w ‖z‖ * (max 0 (u z - ‖z-t • (-e)‖))^2) := by
  have h1 := weighted_cone_int r e hw hi (continuous_const.sub hu) (range_flip hb)
  have h2 := weighted_cone_int t (-e) hw hi hu hb
  have he (z : V) : w ‖z‖ * heatObstacle s r t e z (u z) =
      w ‖z‖ * (max 0 (s-u z - ‖z-r • e‖))^2 +
      w ‖z‖ * (max 0 (u z - ‖z-t • (-e)‖))^2 := by
    rw [heatObstacle, mul_add, sub_right_comm s, smul_neg, sub_neg_eq_add]
  simp_rw [he]
  exact ⟨h1.add h2,integral_add h1 h2⟩

/-- The two center variations simultaneously, including zero steps.
The test function remains fixed in both inequalities. -/
theorem HeatOrdered.heatObstacle_move (ho : HeatOrdered r t e u)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hw : ∀ z : V, 0 ≤ w ‖z‖) (hm : AntitoneOn w (Ici 0))
    (hi : Integrable (fun z : V => w ‖z‖))
    (hu : Continuous u) (hb : ∀ x, u x ∈ Icc 0 s) :
    (∫ z : V, w ‖z‖ * heatObstacle s (r+a) t e z (u z)) ≤
      (∫ z : V, w ‖z‖ * heatObstacle s r t e z (u z)) + a^2 * (∫ z : V, w ‖z‖) ∧
    (∫ z : V, w ‖z‖ * heatObstacle s r (t+a) e z (u z)) ≤
      (∫ z : V, w ‖z‖ * heatObstacle s r t e z (u z)) + a^2 * (∫ z : V, w ‖z‖) := by
  have hn : -t ≤ r := (neg_nonpos.mpr ht).trans hr
  simp_rw [(heatObstacle_split _ _ e hw hi hu hb).2]
  constructor
  · have h := heatCone_move he ha hr hw hm hi (continuous_const.sub hu) (range_flip hb)
      (fun p q hpq hz => sub_le_sub le_rfl (ho r ⟨hn,le_rfl⟩ p q hpq hz))
    simp only [Pi.sub_apply] at h
    linarith only [h]
  · have hv : ∀ p q : V, ‖p-t • (-e)‖ = ‖q-t • (-e)‖ →
        ⟪q,-e⟫_ℝ ≤ ⟪p,-e⟫_ℝ → u p ≤ u q := by
      intro p q hpq hz
      refine ho (-t) ⟨le_rfl,hn⟩ q p ?_ ?_
      · simpa only [neg_smul,smul_neg] using hpq.symm
      · simpa only [inner_neg_right,neg_le_neg_iff] using hz
    have h := heatCone_move (show ‖-e‖ = 1 by rw [norm_neg,he]) ha ht hw hm hi hu hb hv
    linarith only [h]

/-- The displacement error in the full functional, with an arbitrary
center-independent energy E for the same fixed test function. -/
theorem HeatOrdered.heatPenalty_move (ho : HeatOrdered r t e u)
    (he : ‖e‖ = 1) (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hw : ∀ z : V, 0 ≤ w ‖z‖) (hm : AntitoneOn w (Ici 0))
    (hi : Integrable (fun z : V => w ‖z‖))
    (hu : Continuous u) (hb : ∀ x, u x ∈ Icc 0 s)
    {m : ℝ} (hm' : 0 ≤ m) (E : ℝ) :
    let J := fun R T => E + m * ∫ z : V, w ‖z‖ * heatObstacle s R T e z (u z)
    J (r+a) t ≤ J r t + m*a^2*(∫ z : V, w ‖z‖) ∧
    J r (t+a) ≤ J r t + m*a^2*(∫ z : V, w ‖z‖) := by
  obtain ⟨h1,h2⟩ := ho.heatObstacle_move he ha hr ht hw hm hi hu hb
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 hm']
  · linarith only [mul_le_mul_of_nonneg_left h2 hm']

end Neumann
