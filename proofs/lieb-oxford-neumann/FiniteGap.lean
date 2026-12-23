module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FiniteCompact
public import FiniteProgram

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

theorem program_nonempty (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    {n : ℕ} (D : FiniteData b B n) : (programCosts D s).Nonempty := by
  obtain ⟨_,f,u,v,hf,hz,hu,hv,he,_⟩ := energySet_nonempty B hs hsb
  obtain ⟨c,hc,_⟩ := program_upper D hB hf hz hu hv he
  exact ⟨c,hc⟩

theorem finite_le_gap (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    {n : ℕ} (D : FiniteData b B n) :
    finiteMinimum D s ≤ gapMinimum b B s + 12*B^3*step n := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (energySet_nonempty B hs hsb)
  rintro _ ⟨f,u,v,hf,hz,hu,hv,he,rfl⟩
  obtain ⟨c,hc,hupp⟩ := program_upper D hB hf hz hu hv he
  exact sub_le_iff_le_add.mpr ((csInf_le ⟨0, fun _ h => program_nonneg h⟩ hc).trans hupp)

private theorem finite_subseq (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop)
    {A C : ℝ} (h : ∀ i, finiteMinimum (D (ι i)) s ≤ A + C * step (ι i)) :
    ∃ e ∈ energySet b B s, e ≤ A := by
  have hw (i : ℕ) : ∃ (f : V → ℝ) (u v : V), LipschitzWith 1 f ∧ f 0 = 0 ∧
      ‖u‖ ≤ b ∧ ‖v‖ ≤ b ∧ |f u - f v - s| ≤ 2*(step (ι i))^2 ∧
        meshEnergy B (ι i) f ≤ A + (C+1+12*B^3)*step (ι i) := by
    obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt (program_nonempty hB hs hsb (D (ι i)))
      (lt_add_of_pos_right _ (step_pos (ι i)))
    obtain ⟨f,u,v,hf,hz,hu,hv,he,hc''⟩ := program_lower hB hc
    refine ⟨f,u,v,hf,hz,hu,hv,he,?_⟩
    have hi := h i
    unfold finiteMinimum at hi
    linarith
  choose g u v hg hz hu hv he hc using hw
  exact limit_energy hι hg hz hu hv he hc

theorem gapMinimum_mem (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b) :
    gapMinimum b B s ∈ energySet b B s := by
  let D := fun n => (finiteData_exists b B n).some
  obtain ⟨e,he,h⟩ := finite_subseq hB hs hsb D tendsto_id
    (A := gapMinimum b B s) (C := 12*B^3) (fun n => finite_le_gap hB hs hsb (D n))
  have hl : gapMinimum b B s ≤ e := by
    apply csInf_le _ he
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,_,_,_,_,_,_,rfl⟩
    exact dirichlet_nonneg _ _
  exact (hl.antisymm h).symm ▸ he

theorem finiteMinimum_tendsto (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => finiteMinimum (D n) s) atTop (𝓝 (gapMinimum b B s)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_contra hn
    rw [eventually_atTop] at hn
    push Not at hn
    choose ι hι hi using hn
    have ht : Tendsto ι atTop atTop := tendsto_atTop_mono hι tendsto_id
    obtain ⟨e,he,hea⟩ := finite_subseq hB hs hsb D ht (A := a) (C := 0) (by simpa using hi)
    apply (not_le.mpr ha)
    refine (csInf_le ?_ he).trans hea
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,_,_,_,_,_,_,rfl⟩
    exact dirichlet_nonneg _ _
  · intro a ha
    have ht : Tendsto (fun n => gapMinimum b B s + 12*B^3*step n) atTop
        (𝓝 (gapMinimum b B s)) := by
      simpa using (step_tendsto.const_mul (12*B^3)).const_add (gapMinimum b B s)
    filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn
    exact (finite_le_gap hB hs hsb (D n)).trans_lt hn

theorem gapMinimum_pos (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b) :
    0 < gapMinimum b B s :=
  exact_energy_pos hb hbB hs (gapMinimum_mem (hb.trans hbB) hs hsb)

theorem gapRatio_greatest (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b) :
    IsGreatest (gapRatios b B s) (s^3 / gapMinimum b B s) := by
  constructor
  · obtain ⟨f,u,v,hf,_,hu,hv,he,hcost⟩ := gapMinimum_mem (hb.trans hbB) hs hsb
    exact ⟨f,u,v,hu,hv,fun x y _ _ => by simpa [Real.dist_eq] using hf.dist_le_mul x y,
      he,by rw [hcost]⟩
  · intro r hr
    obtain ⟨e,he,rfl⟩ := gapRatio_energy hbB hr
    exact div_le_div_of_nonneg_left (by positivity) (gapMinimum_pos hb hbB hs hsb)
      (csInf_le ⟨0, fun _ h => (exact_energy_pos hb hbB hs h).le⟩ he)

/-- The original supremum is attained and given by finite programs at
all feasible positive gaps, including the full diameter. -/
theorem finite_gap_optimum (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) :
    gapEnvelope b B s ∈ gapRatios b B s ∧
    gapEnvelope b B s = s^3 / gapMinimum b B s ∧
    Tendsto (fun n => s^3 / finiteMinimum (D n) s) atTop (𝓝 (gapEnvelope b B s)) := by
  have hg := gapRatio_greatest hb hbB hs hsb
  have he : gapEnvelope b B s = s^3 / gapMinimum b B s := hg.csSup_eq
  rw [he]
  exact ⟨hg.1,rfl,tendsto_const_nhds.div (finiteMinimum_tendsto (hb.trans hbB) hs hsb D)
    (gapMinimum_pos hb hbB hs hsb).ne'⟩

theorem gap_above_diameter (hbB : b < B) (hs : 2*b < s) : gapRatios b B s = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨f,u,v,hu,hv,hf,he,_⟩
  have h := (le_abs_self _).trans (hf u v (hu.trans hbB.le) (hv.trans hbB.le))
  rw [dist_eq_norm,he] at h
  linarith [norm_sub_le u v]

end Neumann
