module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import ChargeProfile
public import LO_C0_X_Field
public import LO_C0_Y_L11bc
public import LO_C0_Y_WaveSlab
public import LO_C0_Y_L7

@[expose] public section

/-! Application of the scalar comparisons to the actual stopping radius.
Every analytical estimate used below is discharged by a theorem of the
Pálsson archive, v1.1, or by the Neumann project. -/
open MeasureTheory Set Filter
open scoped Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.OneSided (bulkLaw)
noncomputable section
namespace Neumann.Endpoint
variable {h : R3 → ℝ} {C A : ℝ}

private theorem charge_l7 : L7Statement :=
  Y.l7_of X.l3 X.l4 X.l5 X.l6
private theorem charge_l9 : L9Statement :=
  Y.l9_of X.l3 X.l4 X.l4Substitution X.l5 X.l6
private theorem charge_l11 : L11Statement :=
  Y.l11_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6
private theorem charge_l11c : L11cStatement :=
  Y.l11c_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6
private theorem charge_l16 : L16Statement := C0.Z.l16_of charge_l9 charge_l11c

theorem charge_integrable (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) :
    Integrable (fun y => ((raw.r h u y)⁻¹)^4 +
      ‖gradient (fun x => (raw.r h u x)⁻¹) y‖^2) packVolume := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := charge_l7 hh
  obtain ⟨hrep,_,_,_,hq,_⟩ := hz u charge_u_mem.1
  have hg := (memLp_two_iff_integrable_sq_norm hrep.1.aestronglyMeasurable).mp hrep.1
  rw [charge_volume]
  rw [charge_q hm] at hq hg
  exact hq.add hg

theorem charge_bounds_raw (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) :
    let J := 9/10*raw.power h - 3/2 * ∫ t in Ioo (0:ℝ) 1, bulkTerm h t
    Q*raw.power h - P*J ≤ mass4 (raw.r h u) ∧ radiusEnergy (raw.r h u) ≤ G*J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := charge_l7 hh
  obtain ⟨hrep,hdz,_,_,_,_,_,hdd,_,_⟩ := hz u charge_u_mem.1
  have hI := Y.positiveDensity_power_pos hh
  have hu : u ∈ Ioc (0:ℝ) 1 := ⟨charge_u_mem.1,charge_u_mem.2.le⟩
  constructor
  · obtain ⟨_,hB,hB'⟩ := charge_l9 hh
    obtain ⟨_,_,_,hconc,hzero,hcurv,_⟩ := charge_l11 hh
    obtain ⟨hi,hj⟩ := charge_defect_identity hh charge_l16
    unfold mass4
    rw [charge_volume]
    refine charge_mass_bound (B:=raw.B h) (w:=fun t => 3/2 * (bulkLaw t + bulkLaw t^2))
      hI (fun t ht => (hB' t ht).2.2.2.1) hconc hzero ?_ hi hj hB
      (fun t ht => (hB' t ht).2.2.2.2.2) ?_
    · intro t ht
      unfold bulkLaw
      rw [ite_eq_left (show 0 < t ∧ t < 1 from ht)]
      exact charge_weight_lower ht
    · have hk := (hcurv u charge_u_mem.1).2.2.2.1
      unfold d2 at hk
      rw [hdd.deriv,charge_q hm] at hk
      linarith only [hk,sq_nonneg ‖deriv (raw.Z h) u‖]
  · obtain ⟨_,_,_,hv,_,hanti,_⟩ := charge_l11c hh
    obtain ⟨h16,_,hi,_⟩ := charge_l16 hh
    refine charge_gradient_bound (v:=raw.v h) hanti (fun t ht => (hv t ht).2) hi ?_ ?_
    · change 3/8 * (∫ t in Ioo (0:ℝ) 1, C0.W t * raw.v h t) ≤ _
      linarith only [h16]
    · have hk := (hv u hu).1
      rw [hdz.deriv,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
        mul_pow,Y.represents_norm_sq_eq hrep,charge_q hm] at hk
      unfold radiusEnergy
      rw [charge_volume]
      linarith only [hk]

end Neumann.Endpoint
