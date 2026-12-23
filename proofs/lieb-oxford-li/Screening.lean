module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import LawMarginal
public import ChargeProfile
public import LO_T2O_LO_Occupancy
public import LO_C0_TextbookBridge

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
open LiebOxford.Blueprint.T2O

noncomputable section
namespace Neumann.Endpoint
local notation "ν₀" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-!
Pálsson, arXiv 2612.12980v1, Eq. (6), S8 and S10.
We use the trial, overlap and variance proofs directly. Keeping the entire
1/200 Euler reserve avoids the smaller split used in the archive's Theorem 2.
-/
theorem screening (hN : 0 < N) (hh : PositiveDensity h cap decay) (hs : RawState μ h) :
    0 < raw.power h ∧ 0 ≤ oEulerDeficit h ∧ 0 ≤ meanOverlap h μ ∧
    raw.energy h - pairEnergy μ ≤
      9/10 * raw.power h - oEulerDeficit h / 200 - meanOverlap h μ := by
  have ht := trialDensity_of_rawState hN hh hs
  obtain ⟨hr, hv, _, _, _, _, _, _, _, _, _, hnn, _⟩ := T2.A.reserves ht
  have hov := T2.B.overlap_of T2.A.trial hN hh hs
  refine ⟨C0.Y.positiveDensity_power_pos hh, ?_, hov.2.2.1, ?_⟩
  · have hmul : 0 ≤ t2LambdaOne * oEulerDeficit h := hr ▸ hnn
    exact nonneg_of_mul_nonneg_right hmul (by norm_num [t2LambdaOne])
  · have he := (C0.Z.l16_of C0.l9 C0.l11c hh).1
    have htrial := (T2.A.trial ht).1
    unfold t2Alpha at hv
    unfold oEulerDeficit
    linarith only [hov.1,hov.2.1,he,htrial,hv]

theorem gap_at_u : oGap u = g := by
  have hmem : u ∈ Icc (0:ℝ) 1 := by norm_num [u,z]
  have hm := C0.Z.l13Law.2.2.2.2.2.1 u hmem
  have hr : u ^ (1 / 3 : ℝ) = z := by
    rw [u, ← Real.rpow_natCast z 3, ← Real.rpow_mul (by norm_num [z] : 0 ≤ z)]
    norm_num
  rw [oGap, hm, hr, g, u]
  ring

theorem overlap_nonneg (hN : 0 < N) (ht : TrialDensity h cap decay) (X : Config N) :
    0 ≤ overlapLoss h X := by
  by_cases hX : Function.Injective X
  · exact (T2.B.l5Config_of T2.A.trial ht hN X hX).2.2.2.2.2.2.1
  · simp [overlapLoss, hX]

theorem occupancy_at_u (hN : 0 < N) (hh : PositiveDensity h cap decay) (hs : RawState μ h) :
    ∀ᵐ X ∂μ, ENNReal.ofReal (g ^ 2 / 6) *
      (∫⁻ y, ENNReal.ofReal (((raw.r h u y)⁻¹)^4 *
          max (occCount (raw.r h u) X y - 1) 0) ∂packVolume) ≤
        ENNReal.ofReal (overlapLoss h X) := by
  have hu : u ∈ oWindow := by norm_num [u,z,oWindow,oZm,oZp]
  rw [charge_volume, ← gap_at_u]
  filter_upwards [hs.ae_all_pair_ne] with X hX
  apply T2O.LO.occupancy (trialDensity_of_rawState hN hh hs) u hu hN X
  exact fun i j hij => by_contra fun hn => hX i j hn hij

end Neumann.Endpoint
