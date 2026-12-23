module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianDistortion
public import PlateAlign
public import MeridianLaw

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ
variable {B b s δ r t c σ τ : ℝ} {e v x : V} {f : V → ℝ} {n : ℕ} {K : ℝ≥0}

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)
variable {y : X}

/-- Range and prescribed values on the two closed plates. -/
def plateTest (s δ r t : ℝ) (e : V) (f : V → ℝ) : Prop :=
  (∀ z, f z ∈ Icc δ (s-δ)) ∧
  (∀ z ∈ closedBall (r • e) δ, f z = s-δ) ∧
  (∀ z ∈ closedBall ((-t) • e) δ, f z = δ)

/-- A lower bound proved for the fixed limiting centers passes to the
whole fiber of the closed budget set. The two transport estimates are
uniform over the Lipschitz constants of the approximating functions. -/
theorem plateSet_lower (he : ‖e‖ = 1)
    (hy : y ∈ plateSet platePenalty b B s δ r t e)
    (D : MeridianData B y.1.1 y.1.2 δ) {A : ℝ}
    (hl : ∀ (L : ℝ≥0) (u : V → ℝ), LipschitzWith L u →
      plateTest s δ y.1.1 y.1.2 e u → A ≤ plateScore n B u) :
    A ≤ poleScore n y := by
  obtain ⟨a,ha,hp⟩ := D.score_distortion he (.inl rfl) abs_one n
  obtain ⟨d,hd,hm⟩ := D.score_distortion he (.inr rfl) (by norm_num : |(-1:ℝ)| = 1) n
  unfold plateSet at hy
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hy
  have h₁ : Tendsto (fun k => |y.1.1 - (z k).1.1|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hlim.fst_nhds.fst_nhds.const_sub y.1.1).abs
  have h₂ : Tendsto (fun k => |y.1.2 - (z k).1.2|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hlim.fst_nhds.snd_nhds.const_sub y.1.2).abs
  have hs : Tendsto (fun k => poleScore n (z k)) atTop (𝓝 (poleScore n y)) :=
    hlim.snd_nhds.fst_nhds.add (hlim.snd_nhds.snd_nhds.const_mul _)
  have ht : Tendsto (fun k => (1+d*|y.1.2-(z k).1.2|) *
      ((1+a*|y.1.1-(z k).1.1|)*poleScore n (z k))) atTop (𝓝 (poleScore n y)) := by
    simpa using ((h₂.const_mul d).const_add 1).mul (((h₁.const_mul a).const_add 1).mul hs)
  apply ge_of_tendsto ht
  have hw := half_pos D.width_pos
  filter_upwards [h₁.eventually (gt_mem_nhds hw),h₂.eventually (gt_mem_nhds hw)] with k hk hj
  obtain ⟨_,L,u,hu,hv,hup,hum,hE,hH⟩ := hz k
  obtain ⟨hi,hg,hg'⟩ := D.align he hk.le hj.le hu hv hup hum
  have hu' : plateScore n B u ≤ poleScore n (z k) :=
    add_le_add hE (mul_le_mul_of_nonneg_left hH (by positivity))
  exact (hl _ _ hg hg').trans ((hm _ hj.le _ _ hi).trans
    (mul_le_mul_of_nonneg_left ((hp _ hk.le _ _ hu).trans
      (mul_le_mul_of_nonneg_left hu' (by positivity))) (by positivity)))

end Neumann
