module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatPath
public import HeatClose
public import HeatRecovery
public import HeatTrialLimit

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

variable {b l : ℝ}
private theorem heat_path_budget {η A ε : ℝ} (hB : 0 < B) (hb : b < B)
    (hm : 0 < m) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : ‖e‖ = 1)
    (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hst : s ≤ r + t)
    (hf : LipschitzWith 1 v) (hv : ∀ x, v x ∈ Icc 0 s)
    (hp : v (r • e) = s) (hq : v ((-t) • e) = 0)
    (hη : 0 < η) (hε : 0 < ε)
    (hlim : ∀ᶠ h in 𝓝[>] (0 : ℝ), heatDir B m h v ≤ A + η) :
    ∃ (h : ℝ) (u : V → ℝ), 0 < h ∧ HeatTrial b b s e u ∧
      heatCost B m h l s b b e u ≤ A+3*η ∧ (∀ x, |u x-heatAverage h u x| ≤ ε) := by
  let c := 2*(l*(∫ z : V, heatWeight B m ‖z‖))*b^2
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (c/η))
  have hn : 0 < (N:ℝ) := (le_max_left ..).trans_lt hN
  have hn' : 0 < N := by exact_mod_cast hn
  have hnq : c/N ≤ η := ((div_le_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right ..).trans hN.le)))
  have h₁ : Tendsto (fun h : ℝ => m*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul m
  have h₂ : Tendsto (fun h : ℝ =>
      (2*(N:ℝ)+1)*(s*|heatBalanceConstant B m| * Real.sqrt h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      (s*|heatBalanceConstant B m|)).const_mul (2*(N:ℝ)+1)
  have h₀ : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have h₀' : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨h,hpos,hh,hh₁,hh₂,hh₃,hcl⟩ := (h₀.and (h₀'.and
    ((h₁.eventually (gt_mem_nhds zero_lt_one)).and ((h₂.eventually (gt_mem_nhds hη)).and
    (hlim.and (heatAverage_close hε)))))).exists
  obtain ⟨u,hu,hcost⟩ := heat_path hB hb hm hpos hh.le hh₁.le hl hs he hr ht hst hf hv hp hq hn'
  refine ⟨h,u,hpos,hu,?_,hcl _ _ _ _ _ hu⟩
  unfold c at hnq
  linarith only [hcost,hh₃,hh₂,hnq]


theorem heat_endpoints (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (he : ‖e‖ = 1)
    (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hst : s ≤ r + t)
    (hf : LipschitzWith 1 v) (hv : ∀ x, v x ∈ Icc 0 s)
    (hp : v (r • e) = s) (hq : v ((-t) • e) = 0) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B v := by
  apply heatObstacle_recover hb.le hbB he
  intro ε hε
  have hB := hb.trans hbB
  let A := 4*Real.pi/3*dirichlet B v
  let η := 4*Real.pi/3*ε/3
  have hη : 0 < η := by unfold η; positivity
  have hA : 0 ≤ A := mul_nonneg (by positivity) (dirichlet_nonneg ..)
  let l := (A+3*η)/ε
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨m,hm,hlim⟩ := ((eventually_gt_atTop (0:ℝ)).and (heatDir_trial hB hf hη)).exists
  obtain ⟨h,u,hh,hu,hcost,hcl⟩ := heat_path_budget hB hbB hm hl.le hs.le he hr ht hst
    hf hv hp hq hη hε hlim
  obtain ⟨hi,hpen⟩ := heat_lower hB hm hh hu
  obtain ⟨hd,hp'⟩ := heatCost_nonneg B m hh hl.le b b s e u
  unfold heatCost at hcost
  refine ⟨u,heatAverage h u,hu.lip,(hu.average hh).lip,hu.bounds,(hu.average hh).bounds,hcl,?_,?_⟩
  · calc
      _ ≤ _ := hi
      _ ≤ 3/(4*Real.pi)*(A+3*η) := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right hp').trans hcost) (by positivity)
      _ = _ := by unfold A η; field_simp
  · apply hpen.trans
    apply le_of_mul_le_mul_left _ hl
    rw [show l*ε = A+3*η from div_mul_cancel₀ _ hε.ne']
    exact (le_add_of_nonneg_left hd).trans hcost

end Neumann
