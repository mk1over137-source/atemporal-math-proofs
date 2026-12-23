module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPolyFinite
public import LiPolyFace
public import LiPolyDisjoint
public import LiFlagVolume
public import LiMultiplierCap

@[expose] public section

/-!
Sum the unit-ball comparisons on the flag simplices. Finiteness and disjointness up to null
sets allow the simplex volumes to be added exactly.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

variable {ι : Type} {u : ι → R3} {b : ι → ℝ}

/-- The almost-everywhere flag cover and the three face-distance bounds give the normalized
volume lower bound for the whole polytope. -/
theorem sum_flags [Fintype ι] (hc : IsCompact (poly u b))
    (hb : closedBall (0:R3) 1 ⊆ poly u b)
    (hcover : ∀ᵐ x ∂ν, x ∈ poly u b → ∃ v ∈ flags u b, x ∈ flagSimplex v.1 v.2.1 v.2.2)
    (h1 : ∀ x ∈ poly u b, ∀ i, ⟪x,u i⟫ = b i → 1 ≤ ‖x‖^2)
    (h2 : ∀ x ∈ poly u b, ∀ i j, i ≠ j → ⟪x,u i⟫ = b i → ⟪x,u j⟫ = b j → 4/3 ≤ ‖x‖^2)
    (h3 : ∀ x ∈ poly u b, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⟪x,u i⟫ = b i →
      ⟪x,u j⟫ = b j → ⟪x,u k⟫ = b k → 3/2 ≤ ‖x‖^2) :
    1/0.78 ≤ raw.space.real (poly u b) := by
  classical
  let S := (flags_finite u b).toFinset
  let T := fun v : R3 × R3 × R3 => flagSimplex v.1 v.2.1 v.2.2
  let U := fun v => T v ∩ closedBall (0:R3) 1
  have hs (v) : v ∈ S ↔ v ∈ flags u b := Set.Finite.mem_toFinset _
  have hz := hb (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))
  have hf : ν (poly u b) ≠ ⊤ := by
    rw [Y.raw_space_eq,smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.measure_lt_top.ne
  have ht (v) (hv : v ∈ S) : T v ⊆ poly u b := by
    obtain ⟨i,j,k,h⟩ := (hs v).mp hv
    exact flag_subset h hz
  have hsub : (⋃ v ∈ S, T v) ⊆ poly u b := iUnion₂_subset ht
  have hsub' : (⋃ v ∈ S, U v) ⊆ poly u b :=
    iUnion₂_subset fun v hv => inter_subset_left.trans (ht v hv)
  have hl : ball (0:R3) 1 ≤ᵐ[ν] (⋃ v ∈ S, U v) := by
    filter_upwards [hcover] with x hx
    intro h
    have h' := ball_subset_closedBall (show x ∈ ball (0:R3) 1 from h)
    obtain ⟨v,hv,hm⟩ := hx (hb h')
    exact mem_biUnion ((hs v).mpr hv) ⟨hm,h'⟩
  have hd : (S : Set _).Pairwise (Function.onFun (AEDisjoint ν) T) := by
    intro v hv w hw hne
    obtain ⟨i,j,k,h⟩ := (hs v).mp hv
    obtain ⟨i',j',k',h'⟩ := (hs w).mp hw
    exact flag_disjoint h h' hne
  have he := measureReal_biUnion_finset₀ hd (fun _ _ =>
    (flagSimplex_measurable _ _ _).nullMeasurableSet) (fun v hv =>
      (measure_mono (ht v hv)).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne)
  have hr (v) (hv : v ∈ S) : raw.space.real (U v) ≤ 0.78 * raw.space.real (T v) := by
    obtain ⟨i,j,k,h⟩ := (hs v).mp hv
    have hij : i ≠ j := by rintro rfl; exact h.sj.ne h.pi
    have hik : i ≠ k := by rintro rfl; exact h.sk.ne h.qi
    have hjk : j ≠ k := by rintro rfl; exact h.sk.ne h.qj
    exact simplex_volume _ _ _ (flag_lower h (h1 _ h.mp i h.pi)
      (h2 _ h.mq i j hij h.qi h.qj) (h3 _ h.mr i j k hij hik hjk h.ri h.rj h.rk))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.78),mul_comm]
  calc
    _ = raw.space.real (ball (0:R3) 1) := by rw [raw_ball _ zero_le_one,one_pow]
    _ ≤ raw.space.real (⋃ v ∈ S, U v) := ENNReal.toReal_mono
      ((measure_mono hsub').trans_lt (lt_top_iff_ne_top.mpr hf)).ne (measure_mono_ae hl)
    _ ≤ ∑ v ∈ S, raw.space.real (U v) := measureReal_biUnion_finset_le S U
    _ ≤ ∑ v ∈ S, 0.78 * raw.space.real (T v) := Finset.sum_le_sum hr
    _ ≤ _ := by
      rw [← Finset.mul_sum,← he]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hsub hf) (by norm_num)

end YongLi
