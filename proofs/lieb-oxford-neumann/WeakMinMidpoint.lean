module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinBase

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

/-!
## Uniform convexity at prescribed plates

The exact quadratic remainder controls the distance between the gradients
of any two near-minimizers, independently of their Lipschitz constants.
-/

private theorem half_law (n : ℕ) (u v : V) :
    8 * plateLaw n ‖(1/2:ℝ) • (u+v)‖ + ‖u-v‖^2 ≤
      4 * (plateLaw n ‖u‖ + plateLaw n ‖v‖) := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  let q := (1/2:ℝ) * ‖u+v‖
  have ht : plateH q + plateH q ≤ plateH ‖u‖ + plateH ‖v‖ := by
    have hm := mul_le_mul_of_nonneg_right (norm_add_le u v) (plateSlope_nonneg q)
    have h1 := plateH_tangent ‖u‖ q
    have h2 := plateH_tangent ‖v‖ q
    have h0 : ‖u+v‖ * plateSlope q = 2*q*plateSlope q := by unfold q; ring
    linarith only [h0,hm,h1,h2]
  have h := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ n+1)
  unfold q at h
  unfold plateLaw
  linarith only [parallelogram_law_with_norm ℝ u v,h]

private theorem half_bound (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (K+L) ((1/2:ℝ) • (f+g)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (hf.add hg).dist_le_mul x y
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply le_trans _ h
  rw [dist_eq_norm]
  apply mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)

theorem affinePlate_half (hf : affinePlate s δ r t e f) (hg : affinePlate s δ r t e g) :
    affinePlate s δ r t e ((1/2:ℝ) • (f+g)) := by
  obtain ⟨K,hK⟩ := hf.1
  obtain ⟨L,hL⟩ := hg.1
  refine ⟨⟨_,half_bound hK hL⟩,?_,?_⟩
  · intro z hz
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hf.2.1 z hz, hg.2.1 z hz]
    ring
  · intro z hz
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hf.2.2 z hz, hg.2.2 z hz]
    ring

private theorem half_density (n : ℕ) {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    8 * plateDensity n ((1/2:ℝ) • (f+g)) x + ‖gradient f x - gradient g x‖^2 ≤
      4 * (plateDensity n f x + plateDensity n g x) := by
  have he : gradient ((1/2:ℝ) • (f+g)) x = (1/2:ℝ) • (gradient f x + gradient g x) := by
    simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, fderiv_add hf hg, map_smul, map_add]
  have h := half_law n (gradient f x) (gradient g x)
  rw [← he] at h
  simpa only [gradient, LinearIsometryEquiv.norm_map, plateDensity] using h

theorem plateGrad_dist_sq (B : ℝ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    dist (plateGrad B f) (plateGrad B g) ^ 2 =
      ∫ x in ball (0:V) B, ‖gradient f x - gradient g x‖^2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [plateGrad_ae B hf, plateGrad_ae B hg,
    Lp.coeFn_sub (plateGrad B f) (plateGrad B g)] with x hfx hgx hx
  rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hfx, hgx]

theorem plateScore_half (B : ℝ) (n : ℕ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    8 * plateScore n B ((1/2:ℝ) • (f+g)) +
      3/(2*Real.pi) * dist (plateGrad B f) (plateGrad B g) ^ 2 ≤
      4 * (plateScore n B f + plateScore n B g) := by
  have hm := half_bound hf hg
  have a := plateDensity_int hf B n
  have b := plateDensity_int hg B n
  have c := plateDensity_int hm B n
  have d : IntegrableOn (fun x => ‖gradient f x - gradient g x‖^2) (ball (0:V) B) := by
    have h := (plateGrad_memLp B hf).sub (plateGrad_memLp B hg)
    have h' : MemLp (fun x => gradient f x - gradient g x) (↑(2:ℕ))
        (volume.restrict (ball (0:V) B)) := by rw [Nat.cast_ofNat]; exact h
    exact h'.integrable_norm_pow (by decide)
  have h := integral_mono_ae ((c.const_mul 8).add d) ((a.add b).const_mul 4)
    (show ∀ᵐ x ∂volume.restrict (ball (0:V) B), _ from by
      filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, ae_restrict_of_ae hg.ae_differentiableAt]
        with x hfx hgx
      exact half_density n hfx hgx)
  simp only [Pi.add_apply] at h
  rw [integral_add (c.const_mul 8) d, integral_const_mul, integral_const_mul, integral_add a b] at h
  rw [plateScore_int hf, plateScore_int hg, plateScore_int hm, plateGrad_dist_sq B hf hg]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 3/(2*Real.pi))]

end Neumann
