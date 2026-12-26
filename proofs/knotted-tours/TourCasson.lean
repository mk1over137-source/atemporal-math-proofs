-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourRegular

/-!
# The Casson invariant of random Hamiltonian cycles

An ambient isotopy moves a straight embedding to a generic position. There the bounds for the signed sum
over pairs of crossings are proved in the other files. The facts in `PolyakViro` carry them to `a₂`.

The bounds of the other files ask for different first and different second coordinates of the points. A
shear of these two coordinates gives this and changes no crossing.
-/

@[expose] public section

namespace KnottedTours

open PlaneNull TourObservable StraightTour LatticeLimit Equiv

variable {n : ℕ}

/-- The points of a regular position are in generic position. -/
theorem generic_of_regular {y : Fin n → Space} (h : TourObservable.Regular y) : GenericPosition y := by
  have key (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) (hi : l ≠ i) (hj : l ≠ j) :
      det (y j - y i) (y l - y k) ≠ 0 := by
    have hx : y j 0 - y i 0 ≠ 0 := sub_ne_zero.mpr (h.projected.distinct.ne hij.symm)
    intro e
    apply h.projected.off i j k l hi hj hkl.symm
    simp only [det, PiLp.sub_apply] at e
    simp only [PlaneNull.slope]
    field_simp
    linarith
  constructor
  · intro i j k l hij hkl h₁ h₂
    by_cases hl : l ≠ i ∧ l ≠ j
    · exact key i j k l hij hkl hl.1 hl.2
    · have hk : k ≠ i ∧ k ≠ j := by grind
      intro e
      apply key i j l k hij hkl.symm hk.1 hk.2
      simp only [det, PiLp.sub_apply] at e ⊢
      linarith
  · intro i j k l hn
    have := h.space 4 le_rfl _ (List.nodup_iff_injective_get.mp hn)
    convert this using 1
    ext a
    fin_cases a <;> rfl

/-- A linear map that shears the first two coordinates and keeps the third. -/
noncomputable def slide (s t : ℝ) : Space →ₗ[ℝ] Space where
  toFun p := !₂[p 0 + s * p 1, p 1 + t * (p 0 + s * p 1), p 2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t p := by ext i; fin_cases i <;> simp <;> ring

theorem slide_zero (s t : ℝ) (p : Space) : slide s t p 0 = p 0 + s * p 1 := rfl
theorem slide_one (s t : ℝ) (p : Space) : slide s t p 1 = p 1 + t * (p 0 + s * p 1) := rfl
theorem slide_two (s t : ℝ) (p : Space) : slide s t p 2 = p 2 := rfl

theorem slide_injective (s t : ℝ) : Function.Injective (slide s t) := by
  intro p q h
  have h₀ : p 0 + s * p 1 = q 0 + s * q 1 := congrArg (fun r : Space => r 0) h
  have h₁ : p 1 + t * (p 0 + s * p 1) = q 1 + t * (q 0 + s * q 1) :=
    congrArg (fun r : Space => r 1) h
  have h₂ : slide s t p 2 = slide s t q 2 := by rw [h]
  have e₁ : p 1 = q 1 := by rw [h₀] at h₁; linarith
  ext i
  fin_cases i
  · change p 0 = q 0
    rw [e₁] at h₀; linarith
  · exact e₁
  · exact h₂

theorem slide_det (s t : ℝ) (p q r w : Space) :
    det (slide s t q - slide s t p) (slide s t w - slide s t r) = det (q - p) (w - r) := by
  simp only [det, PiLp.sub_apply, slide_zero, slide_one]
  ring

theorem slide_time (s t : ℝ) (p q r w : Space) :
    time (slide s t p) (slide s t q) (slide s t r) (slide s t w) = time p q r w := by
  rw [time, time, slide_det, slide_det]

theorem slide_height (s t : ℝ) (p q r w : Space) :
    height (slide s t p) (slide s t q) (slide s t r) (slide s t w) = height p q r w := by
  rw [height, height, slide_time, slide_two, slide_two]

theorem slide_overSign (s t : ℝ) (p q r w : Space) :
    overSign (slide s t p) (slide s t q) (slide s t r) (slide s t w) = overSign p q r w := by
  classical
  rw [overSign, overSign]
  refine if_congr ?_ (if_congr (by rw [slide_det]) rfl rfl) rfl
  rw [Crosses, Crosses, slide_time, slide_time, slide_height, slide_height]

/-- The shears do not change the signed count. -/
theorem slide_gauss (s t : ℝ) [NeZero n] (y : Fin n → Space) :
    gauss (fun i => slide s t (y i)) = gauss y := by
  classical
  have hb (i k j l : Fin n) : Before (fun i => slide s t (y i)) i k j l ↔ Before y i k j l := by
    simp only [Before, slide_time]
  rw [gauss, gauss]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => if_congr (and_congr (hb ..) (and_congr (hb ..) (hb ..))) ?_ rfl
  rw [slide_overSign, slide_overSign]

private theorem triple {p q r : Space} (h : det (q - p) (r - p) ≠ 0) :
    AffineIndependent ℝ ![p, q, r] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).mp hc
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  apply h
  rw [ha, hb]
  simp only [det, PiLp.sub_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A generic position is a general position in the sense of the other files. -/
theorem GenericPosition.general {y : Fin n → Space} (h : GenericPosition y) (hy : Function.Injective y) :
    GeneralPosition y := by
  intro k hk e he
  have hn (a b : Fin k) (hab : a ≠ b) : e a ≠ e b := he.ne hab
  interval_cases k
  · exact affineIndependent_of_subsingleton ℝ _
  · exact affineIndependent_of_subsingleton ℝ _
  · have : y ∘ e = ![y (e 0), y (e 1)] := by ext a; fin_cases a <;> rfl
    rw [this]
    exact affineIndependent_of_ne ℝ (hy.ne (hn 0 1 (by decide)))
  · have : y ∘ e = ![y (e 0), y (e 1), y (e 2)] := by ext a; fin_cases a <;> rfl
    rw [this]
    have h₁ := hn 0 1 (by decide)
    have h₂ := hn 0 2 (by decide)
    have h₃ := hn 1 2 (by decide)
    exact triple (h.lines _ _ _ _ h₁ h₂ (by grind) (by grind))
  · have : y ∘ e = ![y (e 0), y (e 1), y (e 2), y (e 3)] := by ext a; fin_cases a <;> rfl
    rw [this]
    apply h.planes
    have h₁ := hn 0 1 (by decide)
    have h₂ := hn 0 2 (by decide)
    have h₃ := hn 0 3 (by decide)
    have h₄ := hn 1 2 (by decide)
    have h₅ := hn 1 3 (by decide)
    have h₆ := hn 2 3 (by decide)
    simp; grind

/-- Different points have different projections. -/
theorem GenericPosition.apart {y : Fin n → Space} (h : GenericPosition y) (hn : 3 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (h₀ : y i 0 = y j 0) (h₁ : y i 1 = y j 1) : False := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) := by
    by_contra! hh
    have := Finset.card_le_card (fun k _ => hh k : (Finset.univ : Finset (Fin n)) ⊆ {i, j})
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  apply h.lines i j i k hij (Ne.symm hk.1) (by grind) (by grind)
  simp only [det, PiLp.sub_apply, h₀, h₁]
  ring

private theorem avoid {a b : Fin n → ℝ} (h : ∀ i j, i ≠ j → a i = a j → b i ≠ b j) :
    ∃ s : ℝ, Function.Injective fun i => b i + s * a i := by
  let bad : Set ℝ := Set.range fun p : Fin n × Fin n => (b p.2 - b p.1) / (a p.1 - a p.2)
  obtain ⟨s, hs⟩ := ((Set.finite_range _ : bad.Finite).infinite_compl).nonempty
  refine ⟨s, fun i j e => ?_⟩
  by_contra hij
  change b i + s * a i = b j + s * a j at e
  by_cases h₁ : a i = a j
  · exact h i j hij h₁ (by rw [h₁] at e; linarith)
  · apply hs
    refine ⟨(i, j), ?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr h₁)]
    linarith

/-- Some shear separates the first and the second coordinates. -/
theorem exists_slide {y : Fin n → Space} (h : GenericPosition y) (hn : 3 ≤ n) :
    ∃ s t : ℝ, (Function.Injective fun i => slide s t (y i) 0) ∧
      Function.Injective fun i => slide s t (y i) 1 := by
  obtain ⟨s, hs⟩ := avoid (a := fun i => y i 1) (b := fun i => y i 0)
    fun i j hij h₁ h₀ => h.apart hn hij h₀ h₁
  obtain ⟨t, ht⟩ := avoid (a := fun i => y i 0 + s * y i 1) (b := fun i => y i 1)
    fun i j hij h₀ => absurd (hs h₀) hij
  exact ⟨s, t, hs, ht⟩

/-- See `Solution.lean`. -/
theorem regular_position' (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n → Space)
    (hx : StraightEmbedding x) : ∃ (H : Isotopy) (y : Fin n → Space),
      (∀ i, H.M 1 (x i) = y i) ∧
      (∀ i j, H.M 1 '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j)) ∧
      GenericPosition y ∧ ∀ ω : Perm (Fin n), RegularDiagram (y ∘ ω) := by
  obtain ⟨y, ht, hr⟩ := regularize (by omega) hx.embedded
  obtain ⟨H, h₁, h₂⟩ := isotopy_of_transport ht
  exact ⟨H, y, h₁, h₂, generic_of_regular hr, regular_diagram hn hr (hx.move _ h₁ h₂)⟩

/-- A generic position has the same signed counts as one that fits the other files. -/
theorem GenericPosition.normal {y : Fin n → Space} (hy : GenericPosition y) (hn : 3 ≤ n) [NeZero n] :
    ∃ z : Fin n → Space, GeneralPosition z ∧ Projected z ∧
      ∀ ω : Perm (Fin n), gauss (y ∘ ω) = arrows (z ∘ ω) := by
  obtain ⟨s, t, hs, ht⟩ := exists_slide hy hn
  let z : Fin n → Space := fun i => slide s t (y i)
  have hz : Projected z := by
    refine ⟨hs, fun i j k l hi hj hk e => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [PlaneNull.slope, sub_self, zero_div, zero_mul, zero_add] at e
      exact hk (ht e)
    have hx : z j 0 - z i 0 ≠ 0 := sub_ne_zero.mpr (hs.ne (Ne.symm hij))
    apply hy.lines i j k l hij hk.symm (by grind) (by grind)
    rw [← slide_det s t]
    change det (z j - z i) (z l - z k) = 0
    simp only [PlaneNull.slope] at e
    simp only [det, PiLp.sub_apply]
    field_simp at e
    linarith
  have hinj : Function.Injective y := fun i j e => hs (by simp only [e])
  refine ⟨z, fun k hk e he => (hy.general hinj k hk e he).map' (slide s t).toAffineMap
    (slide_injective s t), hz, fun ω => ?_⟩
  exact (slide_gauss s t (y ∘ ω)).symm.trans
    (gauss_eq (z ∘ ω) fun i => hz.distinct.ne (ω.injective.ne (next_ne (by omega) i)))

/-- See `Solution.lean`. -/
theorem gauss_bounds' :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ y : Fin n → Space,
      GenericPosition y →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k := by
  obtain ⟨c, C, hc, hC, h⟩ := headline
  refine ⟨c / 2, C, half_pos hc, hC, fun n _ hn y hy => ?_⟩
  obtain ⟨z, hg, hz, e⟩ := hy.normal hn
  obtain ⟨hl, hu⟩ := (h n (by omega)).1 z hg hz
  have hk (k : ℤ) := share_atom e k
  have hb : BddAbove (Set.range (atom (tourLaw arrows z))) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact MeasureTheory.measureReal_le_one⟩
  refine ⟨fun k => (hk k).trans_le ((le_ciSup hb k).trans hu), ?_⟩
  by_contra! hh
  have hle : largest (tourLaw arrows z) ≤ c / 2 / (n : ℝ) ^ 2 :=
    ciSup_le fun k => (hk k).symm.trans_le (hh k).le
  have hp : 0 < c / (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  rw [div_right_comm] at hle
  linarith

/-- See `Solution.lean`. -/
theorem gauss_explicit' (n : ℕ) [NeZero n] (hn : 3 ≤ n) (y : Fin n → Space) (hy : GenericPosition y)
    (k : ℤ) :
    share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) ≤ Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n → share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) < 1 - 1 / 840) := by
  classical
  obtain ⟨z, hg, hz, e⟩ := hy.normal hn
  obtain ⟨-, h₁, h₂⟩ := CassonGauss.straight_estimates (by omega) z hz.distinct hz.noncollinear hg
  have hs : share (fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = k) =
      FiniteAtoms.mass (fun ω => (CassonGauss.gauss (EightTrials.straight z) ω : ℝ)) k := by
    rw [share, FiniteAtoms.mass, FiniteAtoms.hits, Fintype.card_perm, Fintype.card_fin]
    simp only [e, reorder hz, Int.cast_inj]
  rw [hs]
  have hb : BddAbove (Set.range fun u : ℤ => FiniteAtoms.mass (fun ω : Perm (Fin n) =>
      (CassonGauss.gauss (EightTrials.straight z) ω : ℝ)) u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    beta_reduce
    rw [FiniteAtoms.mass, FiniteAtoms.hits]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)
  exact ⟨(le_ciSup hb k).trans (Real.le_sqrt_of_sq_le h₁), fun h => by linarith [h₂ h k]⟩

/-- See `Solution.lean`. -/
theorem casson_bounds' :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₂ : Set Space → ℤ, PolyakViro a₂ →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Space, StraightEmbedding x →
        (∀ k : ℤ, share (fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ k : ℤ, c / (n : ℝ) ^ 2 ≤ share fun ω : Perm (Fin n) ↦ a₂ (polygon (x ∘ ω)) = k := by
  obtain ⟨c, C, hc, hC, h⟩ := gauss_bounds'
  refine ⟨c, C, hc, hC, fun a₂ ha n _ hn x hx => ?_⟩
  obtain ⟨H, y, -, h₂, hg, hr⟩ := regular_position' n hn x hx
  have e (ω : Perm (Fin n)) : a₂ (polygon (x ∘ ω)) = gauss (y ∘ ω) :=
    (ha.isotopy _ _ ⟨H, polygon_move _ h₂ ω⟩).trans (ha.formula n hn _ (hr ω))
  simp only [e]
  exact h n hn y hg

private theorem share_mono {P Q : Perm (Fin n) → Prop} (h : ∀ ω, P ω → Q ω) :
    share P ≤ share Q := by
  classical
  unfold share
  gcongr with ω
  exact h ω

/-- See `Solution.lean`. -/
theorem knot_types' :
    ∃ C : ℝ, 0 < C ∧ ∀ a₂ : Set Space → ℤ, PolyakViro a₂ →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Space, StraightEmbedding x →
        (∀ K : Set Space,
          share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤ C / (n : ℝ) ^ 2) ∧
        ∃ O : Finset (Perm (Fin n)), (n : ℝ) ^ 2 / C ≤ O.card ∧ ∀ ω ∈ O, ∀ τ ∈ O, ω ≠ τ →
          ¬AmbientIsotopic (polygon (x ∘ ω)) (polygon (x ∘ τ)) := by
  classical
  obtain ⟨c, C, hc, hC, h⟩ := casson_bounds'
  refine ⟨C, hC, fun a₂ ha n _ hn x hx => ?_⟩
  obtain ⟨hu, -⟩ := h a₂ ha n hn x hx
  refine ⟨fun K => (share_mono fun ω hω => ha.isotopy _ _ hω).trans (hu (a₂ K)), ?_⟩
  let f (ω : Perm (Fin n)) := a₂ (polygon (x ∘ ω))
  choose g hg using fun k : Finset.univ.image f => Finset.mem_image.mp k.2
  have hi : Function.Injective g := fun u v e =>
    Subtype.ext ((hg u).2.symm.trans (e ▸ (hg v).2))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]
    have hs : ∑ k ∈ Finset.univ.image f, share (fun ω : Perm (Fin n) => f ω = k) = 1 := by
      unfold share
      rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
      have := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Perm (Fin n)))
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
      rw [this]
      push_cast
      congr!
    have hle := Finset.sum_le_card_nsmul (Finset.univ.image f)
      (fun k => share fun ω : Perm (Fin n) => f ω = k) _ fun k _ => hu k
    rw [hs, nsmul_eq_mul] at hle
    rw [div_le_iff₀ hC]
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg (n : ℝ))
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
  · intro ω hω τ hτ hne hi'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hτ
    exact hne (congrArg g (Subtype.ext ((hg u).2.symm.trans ((ha.isotopy _ _ hi').trans (hg v).2))))

/-- See `Solution.lean`. -/
theorem knot_explicit' (a₂ : Set Space → ℤ) (ha : PolyakViro a₂) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (x : Fin n → Space) (hx : StraightEmbedding x) (K : Set Space) :
    share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤
        Real.sqrt (1032696 / (5 * n)) ∧
      (16 ≤ n →
        share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) < 1 - 1 / 840) := by
  obtain ⟨H, y, -, h₂, hg, hr⟩ := regular_position' n hn x hx
  have e (ω : Perm (Fin n)) : a₂ (polygon (x ∘ ω)) = gauss (y ∘ ω) :=
    (ha.isotopy _ _ ⟨H, polygon_move _ h₂ ω⟩).trans (ha.formula n hn _ (hr ω))
  have hm : share (fun ω : Perm (Fin n) ↦ AmbientIsotopic (polygon (x ∘ ω)) K) ≤
      share fun ω : Perm (Fin n) ↦ gauss (y ∘ ω) = a₂ K :=
    share_mono fun ω hω => (e ω).symm.trans (ha.isotopy _ _ hω)
  obtain ⟨h₁, h₃⟩ := gauss_explicit' n hn y hg (a₂ K)
  exact ⟨hm.trans h₁, fun h => hm.trans_lt (h₃ h)⟩

end KnottedTours
