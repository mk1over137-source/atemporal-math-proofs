module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierFull

@[expose] public section

/-! The measure on directions is invariant under the antipodal map.
Translation of x by B t ω and reflection of ω exchange the two signs. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

open scoped Pointwise

/-- Reverse a direction on the unit sphere. -/
def antipodal (ω : S) : S := ⟨-ω.val, by simp⟩

/-- The antipodal map preserves normalized sphere measure. -/
theorem antipodal_preserves : MeasurePreserving antipodal unitSphereMeasure unitSphereMeasure := by
  have hm : Measurable antipodal := by unfold antipodal; fun_prop
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,unitSphereMeasure,smul_apply,smul_apply,
    Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  have hc : Ioo (0:ℝ) 1 • (Subtype.val '' (antipodal ⁻¹' s)) =
      -(Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    rw [mem_neg]
    constructor
    · rintro ⟨r,hr,_,⟨ω,hω,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨antipodal ω,hω,rfl⟩,smul_neg _ _⟩
    · rintro ⟨r,hr,_,⟨ω,hω,rfl⟩,he⟩
      have hw : antipodal (antipodal ω) = ω := by ext; simp [antipodal]
      refine ⟨r,hr,_,⟨antipodal ω,show antipodal (antipodal ω) ∈ s by rwa [hw],rfl⟩,?_⟩
      change r • (-ω.val) = x
      change r • ω.val = -x at he
      rw [smul_neg,he,neg_neg]
  rw [hc,Measure.measure_neg]

/-- Starting at the other endpoint and reversing direction exchanges the signs of the
increment. -/
theorem dir_reverse (h : R3 → ℝ) (t e B : ℝ) (x : R3) (ω : S) :
    dirCore e B h t (x + (B*t) • ω.val) (antipodal ω) = dirCore (-e) B h t x ω := by
  unfold dirCore antipodal
  simp only [smul_neg,add_neg_cancel_right,neg_mul,← mul_neg,neg_sub]

/-- At each scale, integration over centers and directions gives the same value for opposite
signs. -/
theorem dir_inner_symm (hh : PositiveDensity h cap decay) (e B t : ℝ) :
    (∫⁻ x, ∫⁻ ω : S, ENNReal.ofReal (dirCore e B h t x ω) ∂unitSphereMeasure ∂ν) =
    ∫⁻ x, ∫⁻ ω : S, ENNReal.ofReal (dirCore (-e) B h t x ω) ∂unitSphereMeasure ∂ν := by
  have : SFinite ν := by unfold Units.space; infer_instance
  have hm := hh.smooth.continuous.measurable
  have hf (d : ℝ) : Measurable (Function.uncurry (fun x ω =>
      ENNReal.ofReal (dirCore d B h t x ω))) := by
    unfold Function.uncurry dirCore flat
    fun_prop
  rw [lintegral_lintegral_swap (hf e).aemeasurable,
    lintegral_lintegral_swap (hf (-e)).aemeasurable,
    ← antipodal_preserves.lintegral_comp (hf e).lintegral_prod_left]
  apply lintegral_congr
  intro ω
  have hi : Measure.IsAddRightInvariant ν := by unfold Units.space; infer_instance
  rw [← lintegral_add_right_eq_self _ ((B*t) • ω.val)]
  exact lintegral_congr (fun x => by rw [dir_reverse])

/-- The full range of scales preserves the equality of the two directed energies. -/
theorem dir_symm (hh : PositiveDensity h cap decay) (e B : ℝ) :
    dirEnergy e B h = dirEnergy (-e) B h :=
  lintegral_congr (dir_inner_symm hh e B)

end YongLi
