module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiCellIntegral

@[expose] public section

/-! §4. A purely Euclidean cell theorem suffices, independently of the density.
A tie can be assigned to the least index. Requiring the existence of
disjoint measurable subsets avoids an arbitrary tie convention. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Disjoint measurable cells with a prescribed outer radius and a uniform lower bound on
their normalized volumes. -/
def GeometricCells : Prop := ∀ {n : ℕ} (X : Config n) (r : Fin n → ℝ),
    (∀ i, 0 < r i) → (∀ i j, i ≠ j → 2*r i ≤ ‖X i - X j‖) →
    ∃ D : Fin n → Set R3, (∀ i, MeasurableSet (D i)) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ i, D i ⊆ closedBall (X i) (Real.sqrt (3/2) * r i)) ∧
      ∀ i, (r i)^3 / 0.78 ≤ raw.space.real (D i)

/-- An injective configuration has positive cell radii bounded by both the local scale and
half the distance to each other site. -/
theorem separation (hh : PositiveDensity h cap decay) (X : Config N) (hx : Function.Injective X) :
    (∀ i, 0 < cellRadius h X i ∧ cellRadius h X i ≤ scale h (X i)) ∧
    (∀ i j, i ≠ j → 2*cellRadius h X i ≤ ‖X i - X j‖) := by
  constructor
  · intro i
    have hi : 0 < scale h (X i) := inv_pos.mpr (weight_pos hh _)
    constructor
    · unfold cellRadius
      refine (Finset.lt_inf'_iff _).mpr ?_
      intro j _
      split
      · exact hi
      · rename_i hji
        exact lt_min hi (half_pos (norm_sub_pos_iff.mpr (hx.ne (Ne.symm hji))))
    · unfold cellRadius
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by simp)
  · intro i j hij
    unfold cellRadius
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (by rw [ite_eq_right hij.symm]; exact min_le_right _ _)

/-- Pulling a set back by translation and positive dilation divides the normalized volume by
the cube of the dilation. -/
theorem volume_scale (x : R3) {s : ℝ} (hs : 0 < s) (D : Set R3)
    (hd : MeasurableSet D) :
    raw.space.real ((fun u => x + s • u) ⁻¹' D) =
       (s^3)⁻¹ * raw.space.real D := by
  let F := D.indicator (fun _ => (1:ℝ))
  let U := (fun u => x + s • u) ⁻¹' D
  have hu : MeasurableSet U := hd.preimage (by fun_prop)
  have hx : (∫ u, F (x+s • u) ∂ν) = raw.space.real U := by
    change (∫ u, U.indicator (fun _ => (1:ℝ)) u ∂ν) = _
    rw [integral_indicator hu,setIntegral_const,smul_eq_mul,mul_one]
  have hf : (∫ u, F u ∂ν) = raw.space.real D := by
    unfold F
    rw [integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one]
  change raw.space.real U = _
  rw [← hx, ← hf, C0.Y.raw_space_eq,integral_smul_measure,integral_smul_measure,
      Measure.integral_comp_smul_of_nonneg volume (fun u => F (x+u)) s (hR:=hs.le),
      finrank_euclideanSpace_fin,integral_add_left_eq_self,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

/-- The integral of the density power over disjoint cells is bounded by its integral over the
whole space. -/
theorem cells_sum (ht : TrialDensity h cap decay) (D : Fin N → Set R3)
    (hm : ∀ i, MeasurableSet (D i)) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    (∑ i, ∫ x in D i, h x ^ (4/3:ℝ) ∂ν) ≤ raw.power h := by
  let f := fun x => h x ^ (4/3:ℝ)
  have hi := ht.power_integrable
  have hu := integral_finsetSum (μ:=ν) (f:=fun i => (D i).indicator f)
    Finset.univ (fun i _ => hi.indicator (hm i))
  simp only [integral_indicator (hm _)] at hu
  unfold Units.power
  rw [← hu]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hi.indicator (hm i))) hi ?_
  intro y
  change (∑ i, (D i).indicator f y) ≤ f y
  by_cases hy : ∃ i, y ∈ D i
  · obtain ⟨i,hy⟩ := hy
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (indicator_of_mem hy f).le
    · intro j _ hji
      exact indicator_of_notMem (Set.disjoint_left.mp (hd i j hji.symm) hy) _
  · push Not at hy
    simp only [indicator_of_notMem (hy _),Finset.sum_const_zero]
    exact Real.rpow_nonneg (ht.positive.pos y).le _

/-- Apply the scaled integral bound on each geometric cell and sum to obtain the packing
estimate. -/
theorem packing_of_cells (geom : GeometricCells) (ht : TrialDensity h cap decay) : Packing h := by
  intro n X hx
  have hh := ht.positive
  obtain ⟨hr,hsep⟩ := separation hh X hx
  obtain ⟨D,hm,hd,hb,hv⟩ := geom X (cellRadius h X) (fun i => (hr i).1) hsep
  refine ⟨fun i => ∫ x in D i, h x ^ (4/3:ℝ) ∂ν, cells_sum ht D hm hd,?_⟩
  intro i
  let s := scale h (X i)
  let U := (fun u => X i + s • u) ⁻¹' D i
  have hs : 0 < s := inv_pos.mpr (weight_pos hh _)
  have hu : MeasurableSet U := (hm i).preimage (by fun_prop)
  have hU : U ⊆ ball (0:R3) (5/4) := by
    intro y hy
    have he := hb i hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le] at he
    rw [mem_ball,dist_zero_right]
    apply lt_of_mul_lt_mul_left _ hs.le
    have hs' : Real.sqrt (3/2) < 5/4 := by rw [Real.sqrt_lt'] <;> norm_num
    exact he.trans_lt (by nlinarith [(hr i).2, Real.sqrt_nonneg (3/2)])
  have ha : (1-3*b h X i)/0.78 = (cellRadius h X i / s)^3 / 0.78 := by
    unfold b s
    ring
  have ha' : (1-3*b h X i)/0.78 ≤ 1/0.78 := by
    rw [ha]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (div_nonneg (hr i).1.le hs.le) (div_le_one_of_le₀ (hr i).2 hs.le)) (by norm_num)
  have hv' : (1-3*b h X i)/0.78 ≤ raw.space.real U := by
    rw [ha,volume_scale _ hs _ (hm i),div_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv i) (inv_nonneg.mpr (pow_nonneg hs.le 3)))
    apply le_of_eq
    ring
  exact (mul_le_mul_of_nonneg_left (cell_integral hh _ hu hU ha' hv') (weight_pos hh _).le).trans_eq
    (scale_integral hh _ _ (hm i))

end YongLi
