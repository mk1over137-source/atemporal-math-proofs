-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourBridge

/-!
# Regular positions

The embeddings, isotopies and diagrams of the statements and those of the other files.
-/

@[expose] public section

namespace KnottedTours

open PlaneNull TourObservable StraightTour LatticeLimit Equiv

variable {n : ℕ}

private theorem seg_mem {a b : Space} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    PolygonMotion.seg a b s ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨s, hs, rfl⟩

theorem StraightEmbedding.embedded {x : Fin n → Space} (h : StraightEmbedding x) : Embedded x where
  inj := h.injective
  off i j k hn _ hs e := h.vertex_edge i j k hn (e ▸ seg_mem hs)
  disjoint i j k l hn _ hs _ ht e := Set.disjoint_left.mp (h.edge_edge i j k l hn)
    (seg_mem hs) (e ▸ seg_mem ht)

/-- The isotopy of the other files in the form of the statements. -/
theorem isotopy_of_transport {x y : Fin n → Space} (h : Transport x y) :
    ∃ H : Isotopy, (∀ i, H.M 1 (x i) = y i) ∧
      ∀ i j, H.M 1 '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j) := by
  obtain ⟨M, hf, hb, h₀, h₁, he⟩ := h
  exact ⟨⟨M, hf, hb, h₀⟩, h₁, he⟩

theorem StraightEmbedding.move {x y : Fin n → Space} (h : StraightEmbedding x) (e : Space ≃ₜ Space)
    (h₁ : ∀ i, e (x i) = y i) (h₂ : ∀ i j, e '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j)) :
    StraightEmbedding y where
  injective i j hij := h.injective (e.injective (by rw [h₁, h₁, hij]))
  vertex_edge i j k hn hm := by
    rw [← h₂, ← h₁, e.injective.mem_set_image] at hm
    exact h.vertex_edge i j k hn hm
  edge_edge i j k l hn := by
    rw [← h₂, ← h₂, Set.disjoint_image_iff e.injective]
    exact h.edge_edge i j k l hn

theorem polygon_move [NeZero n] {x y : Fin n → Space} (e : Space ≃ₜ Space)
    (h : ∀ i j, e '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j)) (ω : Perm (Fin n)) :
    e '' polygon (x ∘ ω) = polygon (y ∘ ω) := by
  rw [polygon, polygon, Set.image_iUnion]
  exact Set.iUnion_congr fun i => h (ω i) (ω (i + 1))

theorem next_ne [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  intro h
  have : (1 : Fin n) = 0 := by simpa using h.symm
  have := congrArg Fin.val this
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  exact one_ne_zero this

private theorem two_ne [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i + 1 + 1 := by
  intro h
  rw [add_assoc] at h
  have : (1 + 1 : Fin n) = 0 := by simpa using h.symm
  have := congrArg Fin.val this
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega)] at this
  exact two_ne_zero this

/-- The point of the segment `p q` over the crossing with `r s`. -/
private theorem meet_plane {p q r s : Space} (h : det (q - p) (s - r) ≠ 0) (i : Fin 3) (hi : i ≠ 2) :
    p i + time p q r s * (q i - p i) = r i + time r s p q * (s i - r i) := by
  have h' : det (s - r) (q - p) ≠ 0 := by
    intro e; apply h; simp only [det] at e ⊢; linarith
  have e₁ : time p q r s * det (q - p) (s - r) = det (r - p) (s - r) := div_mul_cancel₀ _ h
  have e₂ : time r s p q * det (s - r) (q - p) = det (p - r) (q - p) := div_mul_cancel₀ _ h'
  apply mul_right_cancel₀ h
  have e₃ : time r s p q * det (q - p) (s - r) = - det (p - r) (q - p) := by
    rw [← e₂]; simp only [det]; ring
  have : (p i + time p q r s * (q i - p i)) * det (q - p) (s - r) =
      p i * det (q - p) (s - r) + det (r - p) (s - r) * (q i - p i) := by rw [← e₁]; ring
  rw [this]
  have : (r i + time r s p q * (s i - r i)) * det (q - p) (s - r) =
      r i * det (q - p) (s - r) - det (p - r) (q - p) * (s i - r i) := by
    rw [add_mul, mul_right_comm, e₃]; ring
  rw [this]
  fin_cases i
  · simp only [det, PiLp.sub_apply, Fin.zero_eta]; ring
  · simp only [det, PiLp.sub_apply, Fin.mk_one]; ring
  · exact absurd rfl hi

private theorem crosses_det {p q r s : Space} (h : Crosses p q r s) : det (q - p) (s - r) ≠ 0 := by
  intro e
  have := h.1.1
  rw [time, e, div_zero] at this
  exact lt_irrefl _ this

/-- A crossing with equal heights is a common point. -/
private theorem common_point {p q r s : Space} (h : Crosses p q r s)
    (e : height p q r s = height r s p q) : ¬Disjoint (segment ℝ p q) (segment ℝ r s) := by
  have hd := crosses_det h
  have hp : p + time p q r s • (q - p) = r + time r s p q • (s - r) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    by_cases hi : i = 2
    · subst hi; exact e
    · exact meet_plane hd i hi
  have m {p q : Space} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : p + t • (q - p) ∈ segment ℝ p q := by
    rw [segment_eq_image']; exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  exact fun hs => Set.disjoint_left.mp hs (m h.1) (hp ▸ m h.2)

private theorem det_corner {x : Fin n → Space} (h : Projected x) {i j k : Fin n}
    (hn : [i, j, k].Nodup) : det (x j - x i) (x k - x i) ≠ 0 := by
  have hx : x j 0 - x i 0 ≠ 0 := sub_ne_zero.mpr (h.distinct.ne (by simp at hn; grind))
  intro e
  apply h.noncollinear i j k hn
  simp only [det, PiLp.sub_apply] at e
  field_simp
  linarith

/-- Two sides with a common corner do not cross. -/
private theorem no_cross {p q r : Space} (h : det (p - q) (r - q) ≠ 0) : ¬Crosses p q q r := by
  intro hc
  have : time p q q r = 1 := by
    rw [time, div_eq_one_iff_eq]
    intro e; apply h; simp only [det, PiLp.sub_apply] at e ⊢; linarith
  have := hc.1.2
  linarith

private theorem crosses_symm {p q r s : Space} (h : Crosses p q r s) : Crosses r s p q := ⟨h.2, h.1⟩

/-- In general position every closed polygon through all points has a regular diagram. -/
theorem regular_diagram [NeZero n] (hn : 3 ≤ n) {x : Fin n → Space} (h : TourObservable.Regular x)
    (hx : StraightEmbedding x) (ω : Perm (Fin n)) : RegularDiagram (x ∘ ω) := by
  have hc (i j k : Fin n) (hd : [i, j, k].Nodup) :
      det (x (ω j) - x (ω i)) (x (ω k) - x (ω i)) ≠ 0 :=
    det_corner h.projected (by simpa [List.nodup_cons, ω.injective.eq_iff] using hd)
  have adj (i : Fin n) : ¬Crosses (x (ω i)) (x (ω (i + 1))) (x (ω (i + 1))) (x (ω (i + 1 + 1))) :=
    no_cross (hc _ _ _ (by
      have := next_ne (by omega) i; have := next_ne (by omega) (i + 1); have := two_ne hn i
      simp; grind))
  -- the four ends of two crossing sides are distinct
  have four (i j : Fin n) (hi : Crosses (x (ω i)) (x (ω (i + 1))) (x (ω j)) (x (ω (j + 1)))) :
      [i, i + 1, j, j + 1].Nodup := by
    have h₁ : i ≠ j := by
      rintro rfl
      exact crosses_det hi (by simp only [det]; ring)
    have h₂ : i + 1 ≠ j := by rintro rfl; exact adj i hi
    have h₃ : j + 1 ≠ i := by rintro rfl; exact adj j (crosses_symm hi)
    have h₄ : i + 1 ≠ j + 1 := fun e => h₁ (add_right_cancel e)
    have := next_ne (by omega) i; have := next_ne (by omega) j
    simp; grind
  constructor
  · exact fun i j k hd => hc i j k hd
  · intro i j hi e
    have hd := four i j hi
    exact common_point hi e (hx.edge_edge _ _ _ _ (by
      simpa [List.nodup_cons, ω.injective.eq_iff] using hd))
  · intro i j k hjk hj hk e
    simp only [Function.comp_apply] at hj hk e
    have dj := four i j hj
    have dk := four i k hk
    by_cases hs : [i, i + 1, j, j + 1, k, k + 1].Nodup
    · have hx0 (a : Fin n) : x (ω a) 0 ≠ x (ω (a + 1)) 0 :=
        h.projected.distinct.ne (ω.injective.ne (next_ne (by omega) a))
      have slope_ne {a : Fin n} (ha : Crosses (x (ω i)) (x (ω (i + 1))) (x (ω a)) (x (ω (a + 1))))
          : PlaneNull.slope (x (ω i), x (ω (i + 1))) ≠ PlaneNull.slope (x (ω a), x (ω (a + 1))) :=
        h.projected.nonparallel _ _ _ _ (by
          simpa [List.nodup_cons, ω.injective.eq_iff] using four i a ha)
      apply h.separate (ω i) (ω (i + 1)) (ω j) (ω (j + 1)) (ω k) (ω (k + 1))
        (by simpa [List.nodup_cons, ω.injective.eq_iff] using hs)
      rw [cut_time (hx0 i) (hx0 j) (slope_ne hj), cut_time (hx0 i) (hx0 k) (slope_ne hk), e]
    -- sides with a common corner would cross side `i` at this corner
    have shared (a : Fin n)
        (ha : Crosses (x (ω i)) (x (ω (i + 1))) (x (ω a)) (x (ω (a + 1))))
        (hb : Crosses (x (ω i)) (x (ω (i + 1))) (x (ω (a + 1))) (x (ω (a + 1 + 1))))
        (e : time (x (ω i)) (x (ω (i + 1))) (x (ω a)) (x (ω (a + 1))) =
          time (x (ω i)) (x (ω (i + 1))) (x (ω (a + 1))) (x (ω (a + 1 + 1)))) : False := by
      have hd := hc (a + 1) a (a + 1 + 1) (by
        have := next_ne (by omega) a; have := next_ne (by omega) (a + 1); have := two_ne hn a
        simp; grind)
      have e₀ := meet_plane (crosses_det ha) 0 (by decide)
      have e₁ := meet_plane (crosses_det ha) 1 (by decide)
      have f₀ := meet_plane (crosses_det hb) 0 (by decide)
      have f₁ := meet_plane (crosses_det hb) 1 (by decide)
      rw [e] at e₀ e₁
      have g₀ := e₀.symm.trans f₀
      have g₁ := e₁.symm.trans f₁
      have hu := ha.2.2
      generalize time (x (ω a)) (x (ω (a + 1))) (x (ω i)) (x (ω (i + 1))) = u at g₀ g₁ hu
      generalize time (x (ω (a + 1))) (x (ω (a + 1 + 1))) (x (ω i)) (x (ω (i + 1))) = v at g₀ g₁
      apply hd
      have hu' : 1 - u ≠ 0 := by linarith
      apply mul_left_cancel₀ hu'
      simp only [det, PiLp.sub_apply]
      linear_combination (x (ω (a + 1 + 1)) 1 - x (ω (a + 1)) 1) * g₀ -
        (x (ω (a + 1 + 1)) 0 - x (ω (a + 1)) 0) * g₁
    have hcase : k = j + 1 ∨ j = k + 1 := by
      simp at hs dj dk; grind
    rcases hcase with rfl | rfl
    · exact shared j hj hk e
    · exact shared k hk hj e.symm

/-- The probability of a value of the signed sum, in the notation of the other files. -/
theorem share_atom [NeZero n] {g : Perm (Fin n) → ℤ} {z : Fin n → Space}
    (h : ∀ ω, g ω = arrows (z ∘ ω)) (k : ℤ) :
    share (fun ω : Perm (Fin n) => g ω = k) = atom (tourLaw arrows z) k := by
  classical
  rw [tourLaw.atom_count, share, Fintype.card_fin]
  simp only [h]

end KnottedTours
