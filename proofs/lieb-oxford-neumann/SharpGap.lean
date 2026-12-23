module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Surgery
public import Orthogonal
public import LocalCost
public import ExactLimit
public import Cubic
public import Stationary

@[expose] public section

/-!
# The sharp small-gap coefficients on nested three-dimensional balls

The repaired antipodal trial realizes its unscaled central gap with Lipschitz
bound one. Its added energy is at most C h⁷. Both the limit for the quadratic
deficit and the expansion through cubic order below are unconditional.
-/
open Set Metric Filter
open scoped Topology Asymptotics
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B : ℝ}

/-- A genuine admissible ratio at each sufficiently small core radius. -/
theorem repaired_trial_bound (hb : 0 < b) (hbB : b < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε > 0, ∀ h : ℝ, 0 < h → h < ε →
      ∃ r ∈ gapRatios b B (gap (offset B b) h),
        (gap (offset B b) h)^3 / (cost (offset B b) h + C*h^7) ≤ r := by
  let Q := offset B b
  let M := slopeError B b
  let v := b • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hv : ‖v‖ = b := by simp [v, norm_smul, Real.norm_of_nonneg hb.le]
  have hn : ‖-v‖ ≤ b := by rw [norm_neg, hv]
  have hm : 0 ≤ M := by
    have hr := regSlope_nonneg (hb.trans hbB) hbB hb.le
    unfold M slopeError
    positivity
  let S := {h : ℝ | 4*h < b ∧ b+h < B ∧ 9*M*h^2 < 1/2 ∧
    0 < 4+Q*h ∧ gap Q h < 4*(B-b)}
  have ho : IsOpen S := by
    unfold S gap
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hz : (0 : ℝ) ∈ S := by
    simp [S, gap, hb, hbB]
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨128*(8*M)^2, by positivity, ε,hε,?_⟩
  intro h hh hd
  obtain ⟨hsb,hB,hM,hq,hsmall⟩ := hs (show h ∈ ball (0 : ℝ) ε by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]; exact hd)
  have hhb : h ≤ b := by linarith
  obtain ⟨e,hl,hsupp,hv0,hn0,hf,hp,hneg⟩ := surgery hbB hv hh hsb.le hB hM.le
  let f := trial B h v + e
  have hgap : f v - f (-v) = gap Q h := by
    simp only [f, Pi.add_apply, hv0, hn0, add_zero]
    exact trial_gap hbB hv hh hhb
  have hpos : 0 < gap Q h := by
    rw [show gap Q h = h*(4+Q*h) by unfold gap; ring]
    exact mul_pos hh hq
  have henergy := (gap_energy_bound hb hbB hpos hsmall hv.le hn (f := f) hf hgap).1
  refine ⟨(gap Q h)^3 / dirichlet B f, ⟨f,v,-v,hv.le,hn,hf,hgap,rfl⟩, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) henergy
  unfold f
  rw [cone_energy_split hv hh hhb hB hf hp hneg]
  exact add_le_add_right (local_cost (K := 8*M) hh (by positivity) hl hsupp) _

/-- The exact limiting second-order deficit, for either sign of Q and for Q = 0. -/
theorem small_gap_second_order (hb : 0 < b) (hbB : b < B) :
    Tendsto (fun d => (8 + 3/4 * offset B b * d - gapEnvelope b B d) / d^2)
      (𝓝[>] 0) (𝓝 (3*(offset B b)^2/128)) :=
  exact_limit_of_trial hb hbB (repaired_trial_bound hb hbB)

/-- The first three corrections, with a uniform fourth-order remainder.
The supremum need not be attained. -/
theorem small_gap_cubic (hb : 0 < b) (hbB : b < B) :
    (fun d => gapEnvelope b B d - cubicModel (offset B b) d) =O[𝓝[>] (0 : ℝ)]
      (fun d => d^4) := by
  let Q := offset B b
  obtain ⟨C,_,ε,hε,ht⟩ := repaired_trial_bound hb hbB
  obtain ⟨K,hK,δ,hδ,hc⟩ := cubic_uniform Q C
  obtain ⟨_,_,ρ,hρ,hs⟩ := small_gap_bounds hb hbB
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hρ,
    Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT (sub_pos.mpr hbB)] with d hd hdδ hdρ hdb hdB
  have hq := (hc d hd.1 hdδ.2).1
  obtain ⟨h,hh,he⟩ := prescribed_gap (M := 0) (Q := Q) hd.1
    (by simp) (by simp only [zero_mul, add_zero]; linarith)
  simp only [normalizedGap, zero_mul, add_zero, div_one] at he
  obtain ⟨hne,hbd,_,_⟩ := hs d hd.1 hdρ.2
  obtain ⟨hq',hlo,hhi⟩ := hc h hh.1 (hh.2.trans_lt hdδ.2)
  have hstat := stationary_majorant hb hbB hd.1 (by linarith [hdB.2])
    (by linarith [hdb.2]) hne hh.1 he hq'
  obtain ⟨r,hr,hle⟩ := ht h hh.1 (hh.2.trans_lt hd.2)
  have hleft := hlo.trans hle
  rw [he] at hleft hhi
  have hr' : r ∈ gapRatios b B d := he ▸ hr
  have hlow : cubicModel Q d - K*h^4 ≤ gapEnvelope b B d := hleft.trans (le_csSup hbd hr')
  have hupp := hstat.trans hhi
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le hh.2 4) hK.le
  change ‖gapEnvelope b B d - cubicModel Q d‖ ≤ K * ‖d^4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ d^4), abs_le]
  constructor <;> linarith only [hlow,hupp,hpow]

end Neumann
