module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateStability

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

/-- A static comparison at the two limiting centers suffices for
the analytic part of the variation argument. -/
theorem plateSet_variation (he : ‖e‖ = 1) (hy : y ∈ plateSet platePenalty b B s δ r t e)
    (hm : IsMinOn (poleScore n) (plateSet platePenalty b B s δ r t e) y)
    (hB : poleScore n y ≤ B^3)
    (D : MeridianData B y.1.1 y.1.2 δ) (L : D.Mechanics)
    (hf : LipschitzWith K f) (hv : plateTest s δ y.1.1 y.1.2 e f)
    (Hf : D.Slice L n e f)
    (hmin : ∀ (J : ℝ≥0) (u : V → ℝ), LipschitzWith J u →
      plateTest s δ y.1.1 y.1.2 e u → plateScore n B f ≤ plateScore n B u) :
    (y.1.1 < b → poleVariation (plateSet platePenalty b B s δ r t e) n y
      (3*D.traction y.1.1)) ∧
    (y.1.2 < b → poleVariation (plateSet platePenalty b B s δ r t e) n y
      (-3*D.traction (-y.1.2))) := by
  obtain ⟨hr,ht⟩ := (plateSet_box hy).1
  have hu := plateSet_lower he hy D hmin
  obtain ⟨hv,hp,hq⟩ := hv
  have hEq : plateScore n B f = poleScore n y := hu.antisymm
    (isMinOn_iff.mp hm _ (plateSet_of_score hr ht hf hv hp hq (n := n) (by linarith)))
  have hc {c σ : ℝ} (hc : c = y.1.1 ∨ c = -y.1.2) (hs : |σ|=1) :
      plateScore n B (D.moved e c σ 0 f) = poleScore n y ∧
      HasDerivAt (fun τ => plateScore n B (D.moved e c σ τ f)) (3*σ*D.traction c) 0 ∧
      ∀ᶠ τ in 𝓝[>] (0:ℝ), plateScore n B (D.moved e c σ τ f) ≤ B^3+1 := by
    have h₀ : plateScore n B (D.moved e c σ 0 f) = poleScore n y := by
      simpa [hEq] using (D.moved_score Hf he hc hs hf).self_of_nhds
    have hd := D.moved_score_deriv Hf he hc hs hf
    refine ⟨h₀,hd,?_⟩
    have hi : plateScore n B (D.moved e c σ 0 f) < B^3+1 := by linarith
    filter_upwards [hd.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) |>.eventually
      (gt_mem_nhds hi)] with τ hτ using hτ.le
  constructor
  · intro h
    obtain ⟨h₀,hd,hi⟩ := hc (.inl rfl) abs_one
    rw [mul_one] at hd
    refine ⟨_,h₀,hd,?_⟩
    filter_upwards [D.move_upper he hf hv hp hq,hi,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h))] with τ hτ hE hpos hτb
    obtain ⟨J,hg,hv',hp',hq'⟩ := hτ
    have hR : y.1.1+τ ∈ Icc r b :=
      ⟨hr.1.trans (le_add_of_nonneg_right (show 0 < τ from hpos).le),
        by change τ < b-y.1.1 at hτb; linarith⟩
    exact ⟨_,plateSet_of_score hR ht hg hv' hp' hq' hE,le_rfl⟩
  · intro h
    obtain ⟨h₀,hd,hi⟩ := hc (.inr rfl) (by norm_num : |(-1:ℝ)| = 1)
    rw [mul_neg_one] at hd
    refine ⟨_,h₀,hd,?_⟩
    filter_upwards [D.move_lower he hf hv hp hq,hi,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h))] with τ hτ hE hpos hτb
    obtain ⟨J,hg,hv',hp',hq'⟩ := hτ
    have hT : y.1.2+τ ∈ Icc t b :=
      ⟨ht.1.trans (le_add_of_nonneg_right (show 0 < τ from hpos).le),
        by change τ < b-y.1.2 at hτb; linarith⟩
    exact ⟨_,plateSet_of_score hr hT hg hv' hp' hq' hE,le_rfl⟩

end Neumann
