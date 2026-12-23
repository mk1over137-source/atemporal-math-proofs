module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiOverlapMoment
public import LiOverlapRay

@[expose] public section

/-! Yong Li, Hexagon 2612.02335v1, Lemma 6.
The final theorem below isolates the remaining geometric inputs. All
charge integrals and radial energies use the actual three-dimensional
tangent-ball mass. The theorem does not assert the cosine integration
or the comparison to the original spatial overlap. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap
open Metric Filter
open scoped Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.BlueprintVerify.ObstacleLift

/-- Hypotheses at one site in the author's rescaled units. This uses
the excess before its cutoff at 3/4. The positive and negative weighted
errors can be chosen independently. -/
structure Site (f : R3 → ℝ) (a z d : ℝ) where
  smooth : ContDiff ℝ 1 f
  pos : ∀ x, 0 < f x
  /-- Nonnegative weight controlling the squared, capped excess above unit density. -/
  posWt : R3 → ℝ
  /-- Nonnegative weight controlling the squared deficit below unit density. -/
  negWt : R3 → ℝ
  contP : Continuous posWt
  contN : Continuous negWt
  nnP : ∀ x, 0 ≤ posWt x
  nnN : ∀ x, 0 ≤ negWt x
  above : ∀ x ∈ ball (0:R3) 2,
    max (f x - 1 - max (f x - (17/10)^3) 0) 0 ^ 2 ≤ ‖x‖ * posWt x
  below : ∀ x, max (1-f x) 0 ^ 2 ≤ ‖x‖ * negWt x
  intP : (∫ x in ball (0:R3) 2, posWt x ∂raw.space) ≤ a^2
  intN : (∫ x in ball (0:R3) (5/2), negWt x ∂raw.space) ≤ z^2
  excess : (∫ x in ball (0:R3) 2, max (f x - (17/10)^3) 0 ∂raw.space) ≤ d

/-- Only the first moments are needed. -/
structure Moments (ω : R3) : Prop where
  ball_le : ∀ t ∈ Ioc (0:ℝ) (5/4), tangent ω (fun x => ‖x‖) t ≤ 6/5*t^4
  shell_le : ∀ t ∈ Ioc (0:ℝ) (5/4), shell ω (fun x => ‖x‖) t ≤ 2

/-- A positive density gives a nonnegative shell mean in each unit direction. -/
lemma shell_pos {ω : R3} (hω : ‖ω‖ = 1) {f : R3 → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (t : ℝ) : 0 ≤ shell ω f t := by
  have h := shell_mono hω (f := fun _ => 0) continuous_const hf (fun x => (hp x).le) t
  simpa [shell] using h

variable {f : R3 → ℝ} {a z d β ξ r : ℝ}

/-- Bound the initial tangent mass by the ball volume, the weighted positive deviation and the
excess mass. -/
lemma first_ball (D : Site f a z d) {ω : R3} (hω : ‖ω‖ = 1)
    (M : Moments ω) (hr : 0 < r) (hu : r ≤ 1) (ha : 0 ≤ a) :
    tangent ω f r ≤ r^3 + Real.sqrt (6/5)*r^2*a + d := by
  let g := fun x => max (f x - (17/10)^3) 0
  have hf := D.smooth.continuous
  have hg : Continuous g := by unfold g; fun_prop
  have hb : 2*r ≤ 2 := by linarith
  have he := (tangent_le hω hg (fun x => le_max_right _ _) hr hb).trans D.excess
  have hi := tangent_deviation hω hr hb ha
    ((hf.sub (continuous_const (y := 1))).sub hg) D.contP D.nnP D.above D.intP
    (M.ball_le r ⟨hr,by linarith⟩)
  erw [tangent_sub ω (hf.sub continuous_const) hg, tangent_sub ω hf continuous_const,
    tangent_const ω hr] at hi
  linarith only [hi,he]

/-- Bound the mass at radius `5/4` from below using the weighted negative deviation. -/
lemma last_ball (D : Site f a z d) {ω : R3} (hω : ‖ω‖ = 1)
    (M : Moments ω) (hz : 0 ≤ z) :
    (5/4)^3 - Real.sqrt (6/5)*(5/4)^2*z ≤ tangent ω f (5/4) := by
  have ht : (0:ℝ) < 5/4 := by norm_num
  have hi := tangent_deviation hω ht (by norm_num : (2:ℝ)*(5/4) ≤ 5/2) hz
    ((continuous_const (y := 1)).sub D.smooth.continuous) D.contN D.nnN
    (fun x _ => D.below x) D.intN (M.ball_le _ ⟨ht, le_rfl⟩)
  erw [tangent_sub ω continuous_const D.smooth.continuous, tangent_const ω ht] at hi
  linarith only [hi]

/-- Construct the radial charge and shell data from the rescaled site and its moment bounds. -/
def tangentRay (D : Site f a z d) {ω : R3} (hω : ‖ω‖ = 1)
    (M : Moments ω) (hr : 0 < r) (hu : r ≤ 1) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    Ray r a z d where
  Q := tangent ω f
  p := shell ω f
  cont := (shell_cont ω D.smooth.continuous).continuousOn
  nonneg := fun t _ => shell_pos hω D.smooth.continuous D.pos t
  deriv_eq := fun _ ht => tangent_deriv ω D.smooth (hr.trans_le ht.1)
  pos := fun _ ht => tangent_pos (hr.trans_le ht.1) D.smooth.continuous D.pos
  first := first_ball D hω M hr hu ha
  last := last_ball D hω M hz
  shell := integrated_shortfall hω hr (by linarith) D.smooth.continuous D.contN D.nnN
    D.below D.intN (fun t ht => M.shell_le t ⟨hr.trans_le ht.1, ht.2⟩)

/-- In an active cap direction, the tangent mass reaches one and the energy up to that radius
controls the cubed directional margin. -/
theorem tangent_energy (D : Site f a z d) {ω : R3} (hω : ‖ω‖ = 1) (M : Moments ω)
    (hβ : 0 < β) (ha : 0 ≤ a) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hm : 0 < margin β a z d) (hξ : 1 - margin β a z d < ξ) (hξ1 : ξ ≤ 1) :
    ∃ R ∈ Icc (β/ξ) (5/4), tangent ω f R = 1 ∧
      27/16 * (margin β a z d - 1 + ξ)^3 ≤
        ∫ t in (β/ξ)..R, energy (tangent ω f) t := by
  obtain ⟨hr,hu,_⟩ := cap_shift hβ ha hd hm hξ hξ1
  exact ray_bound hβ ha hd hm hξ hξ1 (tangentRay D hω M hr hu ha hz)

/-- Auxiliary angular variable ξ is the cosine to a fixed nearest
neighbor. To use the result, one must supply the normalized polar
comparison to L, where L denotes the paper's sᵢ Lᵢ after rescaling.
The angular average in this interface is split into cosine and azimuth.
The probability space α may be the uniform azimuth measure. -/
theorem overlap_of_polar {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (D : Site f a z d) (hβ : 0 < β) (ha : 0 ≤ a)
    (hz : 0 ≤ z) (hd : 0 ≤ d) {L : ℝ} (hL : 0 ≤ L)
    (ω : ℝ → α → R3) (F : ℝ → α → ℝ)
    (hω : ∀ x n, ‖ω x n‖ = 1) (M : ∀ x n, Moments (ω x n))
    (hF : ∀ x ∈ Ioo (1 - margin β a z d) 1, Integrable (F x) μ)
    (hE : ∀ x ∈ Ioo (1 - margin β a z d) 1, ∀ n,
      ∀ R ∈ Icc (β / x) (5 / 4), tangent (ω x n) f R = 1 →
        (∫ t in (β / x)..R, energy (tangent (ω x n) f) t) ≤ F x n)
    (hi : IntervalIntegrable (fun x => ∫ n, F x n ∂μ) volume (1 - margin β a z d) 1)
    (hpolar : 0 < margin β a z d →
      1 / 4 * (∫ x in (1 - margin β a z d)..1, ∫ n, F x n ∂μ) ≤ L) :
    27/256 * max (margin β a z d) 0 ^ 4 ≤ L := by
  rcases lt_or_ge 0 (margin β a z d) with hm|hm
  · rw [max_eq_left hm.le]
    refine (cap_integral hm hi ?_).trans (hpolar hm)
    intro x hx
    have hf : ∀ n, 27/16*(margin β a z d - 1 + x)^3 ≤ F x n := by
      intro n
      obtain ⟨R,hR,he,hr⟩ := tangent_energy D (hω x n) (M x n) hβ ha hz hd hm hx.1 hx.2.le
      exact hr.trans (hE x hx n R hR he)
    simpa using integral_mono (integrable_const _) (hF x hx) hf
  · rw [max_eq_right hm]
    simpa using hL

end Neumann.YongLi.Overlap
