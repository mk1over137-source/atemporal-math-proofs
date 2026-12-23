module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import StreamIntegral

@[expose] public section

/-!
# A primitive on the closed meridian

Each horizontal section ends on the outer circle. Integrate the first
component horizontally from the axis and add a correction depending
only on height. The correction is defined by a single integral, even
at the two poles where the radius has no finite derivative. The closed
form identity is needed only on the meridian, never inside a hole.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

variable {B r t δ : ℝ} {p : H}

theorem meridian_horizontal (hp : p ∈ meridianSet B r t δ) :
    p.1 ≤ (meridianArc 0 B p.2).1 ∧
    ∀ s ∈ uIcc p.1 (meridianArc 0 B p.2).1, (s,p.2) ∈ meridianSet B r t δ := by
  obtain ⟨hρ,hB,hr,ht⟩ := hp
  change p.1^2 + (p.2-0)^2 ≤ B^2 at hB
  have h : p.1^2 ≤ B^2 - (p.2-0)^2 := by linarith
  have he : (meridianArc 0 B p.2).1^2 = B^2 - (p.2-0)^2 :=
    Real.sq_sqrt ((sq_nonneg _).trans h)
  have ha : p.1 ≤ (meridianArc 0 B p.2).1 :=
    le_of_sq_le_sq (h.trans he.ge) (Real.sqrt_nonneg _)
  refine ⟨ha,?_⟩
  rw [uIcc_of_le ha]
  intro s hs
  have h₁ := pow_le_pow_left₀ hρ hs.1 2
  have h₂ := pow_le_pow_left₀ (hρ.trans hs.1) hs.2 2
  simp only [meridianSet, mem_ofPred_eq, meridianSq] at hr ht ⊢
  exact ⟨hρ.trans hs.1,by linarith,by linarith,by linarith⟩

theorem exists_meridian_primitive {A E C : H → ℝ}
    (hA : Continuous A) (hE : Continuous E) (hC : Continuous C)
    (hd : ∀ s z, HasDerivAt (fun y => A (s,y)) (C (s,z)) z)
    (hc : ∀ x ∈ meridianSet B r t δ,
      HasDerivAt (fun s => E (s,x.2)) (C x) x.1) :
    ∃ P : H → ℝ, ∀ x ∈ meridianSet B r t δ,
      HasFDerivAt P (A x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        E x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  let R := meridianArc 0 B
  let g : ℝ → ℝ := fun z => E (R z) - streamHorizontal C (R z)
  have hg : Continuous g := (hE.comp (meridianArc_continuous _ _)).sub
    ((streamHorizontal_continuous hC).comp (meridianArc_continuous _ _))
  refine ⟨fun y => streamHorizontal A y + ∫ z in (0:ℝ)..y.2, g z, ?_⟩
  intro x hx
  have h₁ := streamHorizontal_deriv hA hC hd x
  have h₂ := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x.2)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).comp_hasFDerivAt x
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hsum : streamHorizontal C x + g x.2 = E x := by
    have hslice : Continuous (fun s => C (s,x.2)) :=
      hC.comp (continuous_id'.prodMk continuous_const)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := x.1) (b := (R x.2).1) (f := fun s => E (s,x.2)) (f' := fun s => C (s,x.2))
      (fun s hs => hc (s,x.2) ((meridian_horizontal hx).2 s hs))
      (hslice.intervalIntegrable _ _)
    have hi : streamHorizontal C x + (E (R x.2) - E x) = streamHorizontal C (R x.2) := by
      rw [← show (∫ s in x.1..(R x.2).1, C (s,x.2)) = E (R x.2) - E x from he]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hslice.intervalIntegrable _ _) (hslice.intervalIntegrable _ _)
    unfold g
    linarith
  rw [← hsum,add_smul,← add_assoc]
  exact h₁.add h₂

end Neumann
