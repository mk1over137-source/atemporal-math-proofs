module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiPolyFlag

@[expose] public section

/-!
Extend rays from a point of the polytope until a new defining plane becomes tight. Existing
tight equalities persist along the ray.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space

/-- A plane containing the start and an interior point of a ray segment also contains the far
endpoint. -/
theorem ray_tight {ι : Type} {u : ι → R3} {b : ι → ℝ}
    {p x y : R3} {t : ℝ} {i : ι} (ht : 0 < t)
    (he : x = (1-t) • p + t • y) (hp : ⟪p,u i⟫ = b i) (hx : ⟪x,u i⟫ = b i) :
    ⟪y,u i⟫ = b i := by
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left,hp] at hx
  apply mul_left_cancel₀ ht.ne'
  linarith only [hx]

/-- A compact polytope cannot contain a nonconstant half-line. -/
theorem poly_ray_direction {ι : Type} {u : ι → R3} {b : ι → ℝ}
    (hc : IsCompact (poly u b)) {p x : R3} (hp : p ∈ poly u b) (hne : x ≠ p) :
    ∃ i, 0 < ⟪x-p,u i⟫ := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall p
  have hx : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let w := (|R|+1)/‖x-p‖
  have hw : 0 < w := by unfold w; positivity
  by_contra! h
  have hmem : p + w • (x-p) ∈ poly u b := by
    intro i
    rw [inner_add_left,real_inner_smul_left]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw.le (h i))).trans (hp i)
  have hb := hR hmem
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hw.le] at hb
  unfold w at hb
  rw [div_mul_cancel₀ _ hx.ne'] at hb
  linarith [le_abs_self R]

/-- Take the least positive intersection parameter along the ray from p to x.
The chosen plane is strict at p even if p belongs to other boundary planes. -/
theorem poly_ray {ι : Type} [Fintype ι] {u : ι → R3} {b : ι → ℝ}
    (hc : IsCompact (poly u b)) {p x : R3} (hp : p ∈ poly u b) (hx : x ∈ poly u b)
    (hne : x ≠ p) : ∃ (i : ι) (y : R3) (t : ℝ), y ∈ poly u b ∧ ⟪p,u i⟫ < b i ∧
      ⟪y,u i⟫ = b i ∧ 0 < t ∧ t ≤ 1 ∧ x = (1-t) • p + t • y := by
  classical
  let T := Finset.univ.filter (fun i => 0 < ⟪x-p,u i⟫)
  have hT : T.Nonempty := by
    obtain ⟨i,hi⟩ := poly_ray_direction hc hp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let d := fun i => (b i - ⟪p,u i⟫)/⟪x-p,u i⟫
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T d hT
  have hd : 0 < ⟪x-p,u i⟫ := (Finset.mem_filter.mp hi).2
  have hd' := hd
  rw [inner_sub_left] at hd'
  have hb : 1 ≤ d i := by
    unfold d
    rw [le_div_iff₀ hd,one_mul,inner_sub_left]
    linarith only [hx i]
  have hv := zero_lt_one.trans_le hb
  let y := p + d i • (x-p)
  have hy (j) : ⟪y,u j⟫ = ⟪p,u j⟫ + d i * ⟪x-p,u j⟫ := by
    rw [show y = p + d i • (x-p) from rfl,inner_add_left,real_inner_smul_left]
  refine ⟨i,y,(d i)⁻¹,?_, (sub_pos.mp hd').trans_le (hx i),?_,inv_pos.mpr hv,
    (inv_le_one₀ hv).mpr hb,?_⟩
  · intro j
    rw [hy]
    rcases lt_or_ge 0 ⟪x-p,u j⟫ with hj|hj
    · have hle := (le_div_iff₀ hj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv.le hj)).trans (hp j)
  · rw [hy]
    unfold d
    rw [div_mul_cancel₀ _ hd.ne']
    abel
  · unfold y
    rw [smul_add,inv_smul_smul₀ hv.ne',sub_smul,one_smul]
    abel

end YongLi
