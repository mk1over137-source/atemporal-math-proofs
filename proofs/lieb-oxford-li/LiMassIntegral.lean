module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiMassBudget

@[expose] public section

/-!
Finite lower sums for Yong Li, Hexagon 2612.02335v1, Appendix B.
H may be any integrable profile majorizing the admissible trials.
-/
open MeasureTheory Set Real
noncomputable section
namespace LiMass.Grid

/-- Density multiplying each trial in the continuous lower estimate. -/
def factor (θ α : ℝ) := (1-α^4)*cap θ α/(2*θ^5*(B-α)^3)

/-- Product of the corner weight and trial value before multiplying by cell area. -/
def base (t T a b l z : ℝ) := (1-b^4)*cap t b/(2*T^5*(B-a)^3) * trial T a l z

/-- Each grid cell lies inside the integration domain, with its endpoints in increasing order. -/
theorem bounds {i j : ℕ} (hi : i < 96) (hj : j < 96) :
    2/B ≤ tgrid i ∧ tgrid i ≤ tgrid (i+1) ∧ tgrid (i+1) ≤ 1 ∧
    9/50 ≤ agrid j ∧ agrid j ≤ agrid (j+1) ∧ agrid (j+1) ≤ 4/7 := by
  have hs : (i:ℝ) ≤ 95 := by exact_mod_cast (show i ≤ 95 by omega)
  have ht : (j:ℝ) ≤ 95 := by exact_mod_cast (show j ≤ 95 by omega)
  norm_num [B,tgrid,agrid,p,q]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) j]

/-- Increasing both radii proportionally and shrinking the smaller ball
into the larger one cannot reduce the captured fraction. -/
def CapOrder : Prop :=
  ∀ t θ α b : ℝ, 2/B ≤ t → t ≤ θ → θ ≤ 1 → 9/50 ≤ α → α ≤ b → b ≤ 4/7 →
    0 ≤ cap t b ∧ cap t b ≤ cap θ α

/-- The corner estimate for any admissible trial bounds the integrand below throughout a cell. -/
theorem corner {z : ℝ} {H : ℝ → ℝ → ℝ} (hz : 0 ≤ z) (hc : CapOrder)
    {i j : ℕ} (hi : i < 96) (hj : j < 96)
    {θ α : ℝ} (hx : θ ∈ Icc (tgrid i) (tgrid (i+1)))
    (hy : α ∈ Icc (agrid j) (agrid (j+1)))
    (h : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → factor θ α * trial θ α l z ≤ H θ α)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    base (tgrid i) (tgrid (i+1)) (agrid j) (agrid (j+1)) l z ≤ H θ α := by
  obtain ⟨ht,_,hT,ha,_,hb⟩ := bounds hi hj
  obtain ⟨htθ,hθT⟩ := hx
  obtain ⟨haα,hαb⟩ := hy
  obtain ⟨hf,hf'⟩ := hc _ _ _ _ ht htθ (hθT.trans hT) (ha.trans haα) hαb hb
  have hp : 0 < θ := lt_of_lt_of_le (by norm_num [B] : 0 < 2/B) (ht.trans htθ)
  have hq : 0 < agrid j := lt_of_lt_of_le (by norm_num) ha
  have hB : 0 < B - α := by unfold B; linarith
  have hA : 0 < B - agrid j := by unfold B; linarith
  have hbn : 0 ≤ 1 - (agrid (j+1))^4 :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hbp : 0 ≤ 1 - α^4 := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hpα := hq.trans_le haα
  have hpT := hp.trans_le hθT
  have hk : (1-agrid (j+1)^4)*cap (tgrid i) (agrid (j+1)) /
      (2*tgrid (i+1)^5*(B-agrid j)^3) ≤ factor θ α := by
    unfold factor
    have hfθ := hf.trans hf'
    gcongr
  have htrial : trial (tgrid (i+1)) (agrid j) l z ≤ trial θ α l z := by
    unfold trial
    have hB' : 0 < B := by norm_num [B]
    gcongr
  unfold base
  by_cases hh : 0 ≤ trial (tgrid (i+1)) (agrid j) l z
  · exact (mul_le_mul hk htrial hh (by unfold factor; have := hf.trans hf'; positivity)).trans
      (h l hl hl')
  have hn := h 0 le_rfl zero_le_one
  simp [trial] at hn
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hh)).trans hn

/-- A genuine lower value attained or approached on the cell. -/
def bottom (H : ℝ → ℝ → ℝ) (i j : ℕ) :=
  sInf {r | ∃ θ ∈ Icc (tgrid i) (tgrid (i+1)),
            ∃ α ∈ Icc (agrid j) (agrid (j+1)), r = H θ α}

/-- The scaled trial contribution is at most the cell area times the infimum of the integrand. -/
theorem lower_grid {z : ℝ} {H : ℝ → ℝ → ℝ} (hz : 0 ≤ z) (hc : CapOrder)
    (h : ∀ θ ∈ Icc (2/B) 1, ∀ α ∈ Icc (9/50) (4/7), ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
         factor θ α * trial θ α l z ≤ H θ α)
    {i j : ℕ} (hi : i < 96) (hj : j < 96) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    lower i j l z ≤ (tgrid (i+1)-tgrid i) * ((agrid (j+1)-agrid j) * bottom H i j) := by
  obtain ⟨ht,ht',hT,ha,ha',hb⟩ := bounds hi hj
  have hlow : base (tgrid i) (tgrid (i+1)) (agrid j) (agrid (j+1)) l z ≤ bottom H i j := by
    apply le_csInf
    · exact ⟨_,_,left_mem_Icc.mpr ht',_,left_mem_Icc.mpr ha',rfl⟩
    rintro _ ⟨θ,hθ,α,hα,rfl⟩
    exact corner hz hc hi hj hθ hα (h θ ⟨ht.trans hθ.1,hθ.2.trans hT⟩
      α ⟨ha.trans hα.1,hα.2.trans hb⟩) hl hl'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow
    (sub_nonneg.mpr ha')) (sub_nonneg.mpr ht'))
  unfold lower coeff base
  exact le_of_eq (by ring)

/-- Appendix B with the continuous-parameter integral. It is enough for H to
majorize all the pointwise trials on the retained compact rectangle. -/
theorem dominance {z : ℝ} {H : ℝ → ℝ → ℝ} (hz : 0 ≤ z) (hc : CapOrder)
    (h : ∀ θ ∈ Icc (2/B) 1, ∀ α ∈ Icc (9/50:ℝ) (4/7), ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
         factor θ α * trial θ α l z ≤ H θ α)
    (hi : ∀ θ ∈ Icc (2/B) 1, IntervalIntegrable (H θ) volume (9/50) (4/7))
    (ho : IntervalIntegrable (fun θ => ∫ α in (9/50:ℝ)..4/7, H θ α) volume (2/B) 1) :
    YongLi.CellDominance z (∫ θ in (2/B)..1, ∫ α in (9/50:ℝ)..4/7, H θ α) := by
  have hn (θ : ℝ) (hθ : θ ∈ Icc (2/B) 1) (α : ℝ) (hα : α ∈ Icc (9/50:ℝ) (4/7)) :
      0 ≤ H θ α := by simpa [trial] using h θ hθ α hα 0 le_rfl zero_le_one
  refine ⟨intervalIntegral.integral_nonneg (by norm_num [B]) (fun θ hθ =>
    intervalIntegral.integral_nonneg (by norm_num) (hn θ hθ)), ?_⟩
  let v := fun i j => (tgrid (i+1)-tgrid i) * ((agrid (j+1)-agrid j) * bottom H i j)
  refine ⟨v,fun i hi j hj l hl hl' => lower_grid hz hc h hi hj l hl hl',?_⟩
  have ht0 : tgrid 0 = 2/B := by norm_num [tgrid,q,B]
  have ht1 : tgrid 96 = 1 := by norm_num [tgrid,q]
  have ha0 : agrid 0 = 9/50 := by norm_num [agrid,p]
  have ha1 : agrid 96 = 4/7 := by norm_num [agrid,p]
  have hf (i : ℕ) (hi' : i < 96) :
      IntervalIntegrable (fun θ => ∫ α in (9/50:ℝ)..4/7, H θ α) volume
        (tgrid i) (tgrid (i+1)) := by
    obtain ⟨ht,ht',hT,_⟩ := bounds hi' (show 0 < 96 by omega)
    apply ho.mono_set
    rw [uIcc_of_le ht',uIcc_of_le (by norm_num [B] : 2/B ≤ 1)]
    exact Icc_subset_Icc ht hT
  rw [← ht0, ← ht1, ← intervalIntegral.sum_integral_adjacent_intervals hf]
  refine Finset.sum_le_sum fun i hi' => ?_
  have ih := Finset.mem_range.mp hi'
  obtain ⟨ht,ht',hT,_⟩ := bounds ih (show 0 < 96 by omega)
  unfold v
  rw [← Finset.mul_sum, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on ht' intervalIntegrable_const (hf i ih) ?_
  intro θ hθ
  have hθ' : θ ∈ Icc (2/B) 1 := ⟨ht.trans hθ.1,hθ.2.trans hT⟩
  have hfi (j : ℕ) (jh : j < 96) :
      IntervalIntegrable (H θ) volume (agrid j) (agrid (j+1)) := by
    obtain ⟨_,_,_,ha,ha',hb⟩ := bounds ih jh
    apply (hi θ hθ').mono_set
    rw [uIcc_of_le ha',uIcc_of_le (by norm_num : (9/50:ℝ) ≤ 4/7)]
    exact Icc_subset_Icc ha hb
  rw [← ha0, ← ha1, ← intervalIntegral.sum_integral_adjacent_intervals hfi]
  refine Finset.sum_le_sum fun j hj' => ?_
  have jh := Finset.mem_range.mp hj'
  obtain ⟨_,_,_,ha,ha',hb⟩ := bounds ih jh
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on ha' intervalIntegrable_const (hfi j jh) ?_
  intro α hα
  unfold bottom
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨r,hr,s,hs,rfl⟩
    exact hn r ⟨ht.trans hr.1,hr.2.trans hT⟩ s ⟨ha.trans hs.1,hs.2.trans hb⟩
  exact ⟨θ,hθ,α,hα,rfl⟩

end LiMass.Grid
