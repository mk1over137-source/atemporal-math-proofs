-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourBridge
public import LinkParityDraw

/-!
# The rank of the linking numbers of a polygonal complete graph

A polygonal edge is given by its list of corners. The other files use lists of sides. After a linear
change of coordinates the projection is regular, and the rank bound of the other files applies.
-/

@[expose] public section

namespace KnottedTours

open PlaneNull LinkParity TriangleRank

variable {n : ℕ}

theorem mem_sides {c : List Space} {s : Space × Space} (h : s ∈ sides c) : s.1 ∈ c ∧ s.2 ∈ c := by
  obtain ⟨h₁, h₂⟩ := List.of_mem_zip (show (s.1, s.2) ∈ c.zip c.tail from h)
  exact ⟨h₁, List.mem_of_mem_tail h₂⟩

theorem ne_of_sides {c : List Space} (h : c.IsChain (· ≠ ·)) {s : Space × Space}
    (hs : s ∈ sides c) : s.1 ≠ s.2 := by
  induction c with
  | nil => simp [sides] at hs
  | cons a c ih =>
    cases c with
    | nil => simp [sides] at hs
    | cons b c =>
      rw [List.isChain_cons_cons] at h
      rcases List.mem_cons.mp (show s ∈ (a, b) :: sides (b :: c) from hs) with rfl | hs
      · exact h.1
      · exact ih h.2 hs

/-- The sides of the image of a list of corners, as a list of the other files. -/
noncomputable def draw (A : Space ≃ₗ[ℝ] Space) (c : List Space) : List Side := by
  classical
  exact (sides c).filterMap fun s => if h : A s.1 ≠ A s.2 then some ⟨A s.1, A s.2, h⟩ else none

theorem mem_draw {A : Space ≃ₗ[ℝ] Space} {c : List Space} {e : Side} (h : e ∈ draw A c) :
    ∃ s ∈ sides c, e.p = A s.1 ∧ e.q = A s.2 := by
  classical
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp h
  split_ifs at he with hn
  obtain rfl := Option.some.inj he
  exact ⟨s, hs, rfl, rfl⟩

theorem draw_cons (A : Space ≃ₗ[ℝ] Space) {a b : Space} (h : a ≠ b) (c : List Space) :
    draw A (a :: b :: c) = ⟨A a, A b, A.injective.ne h⟩ :: draw A (b :: c) := by
  classical
  have hs : sides (a :: b :: c) = (a, b) :: sides (b :: c) := rfl
  rw [draw, hs, List.filterMap_cons_some (dite_eq_left (A.injective.ne h))]
  rfl

theorem draw_route (A : Space ≃ₗ[ℝ] Space) {c : List Space} {a b : Space}
    (h : c.IsChain (· ≠ ·)) (ha : c.head? = some a) (hb : c.getLast? = some b) :
    Route (draw A c) (A a) (A b) := by
  induction c generalizing a with
  | nil => simp at ha
  | cons x c ih =>
    obtain rfl : x = a := by simpa using ha
    cases c with
    | nil =>
      obtain rfl : x = b := by simpa using hb
      simpa [draw, sides] using Route.nil (A x)
    | cons y c =>
      rw [List.isChain_cons_cons] at h
      rw [draw_cons A h.1]
      exact Route.cons _ (ih h.2 rfl (by simpa using hb))

/-- The frame of the given coordinates. -/
def flat : Frame := ⟨0, 0, 0⟩

private theorem flat_apply (p : Space) : flat.apply p = p := by
  ext i
  fin_cases i <;> simp [flat, Frame.apply]

private theorem flat_X (p : Space) : flat.X p = p 0 := by rw [Frame.X, flat_apply]

/-- A regular view in the sense of the statements is one of the other files. -/
theorem RegularView.good {A : Space ≃ₗ[ℝ] Space} {G : PolygonalGraph n} (h : RegularView A G) :
    flat.Good (A '' G.points) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [flat_X, flat_X] at e
    rw [h.first p q hp hq e]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ _ ⟨r, hr, rfl⟩ w hw h₀ h₁
    rw [flat_X, flat_X] at h₀
    rw [flat_apply, flat_apply] at h₁
    have : segment ℝ (A p) (A q) = A '' segment ℝ p q :=
      (image_segment ℝ A.toLinearMap.toAffineMap p q).symm
    rw [this] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [h.corner p q r v hp hq hr hv h₀ h₁]

/-- Overcrossings of two disjoint sides in both descriptions, modulo two. -/
theorem cross_eq {A : Space ≃ₗ[ℝ] Space} {G : PolygonalGraph n} (h : RegularView A G) {e f : Side}
    (he : e.On (A '' G.points)) (hf : f.On (A '' G.points)) (hd : Disjoint e.image f.image) :
    (overSign e.p e.q f.p f.q : ZMod 2) = (flat.render e).cross (flat.render f) := by
  classical
  have hx {g : Side} (hg : g.On (A '' G.points)) : g.p 0 ≠ g.q 0 := by
    have := h.good.1.ne hg.1 hg.2 g.ne
    rwa [flat_X, flat_X] at this
  have hr {g : Side} (hg : g.On (A '' G.points)) : flat.render g = piece (g.p, g.q) (hx hg) := by
    rw [Frame.displayed h.good hg]
    simp only [flat_apply]
  have hreg := Frame.regular_pair h.good he hf hd
  rw [hr he, hr hf] at hreg ⊢
  rw [overSign_eq (hx he) (hx hf)]
  by_cases hs : PlaneNull.slope (e.p, e.q) = PlaneNull.slope (f.p, f.q)
  · rw [signed, ite_eq_right (fun hc => hc.1.2.2 hs), Piece.cross, ite_eq_right, Int.cast_zero]
    rintro ⟨x, hx, hy, -⟩
    exact Piece.slope_ne hreg hx hy hs
  · exact signed_mod (hx he) (hx hf) hs

/-- The edges of the image, indexed by sets of two vertices. -/
noncomputable def edges (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) (T : Finset (Fin n)) :
    List Side := by
  classical
  exact if h : T.Nonempty then draw A (G.edge (T.min' h) (T.max' h)) else []

theorem edges_pair (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j : Fin n} (h : i < j) :
    edges A G {i, j} = draw A (G.edge i j) := by
  rw [edges, dite_eq_left (Finset.insert_nonempty i {j}), Finset.min'_pair, Finset.max'_pair,
    min_eq_left h.le, max_eq_right h.le]

theorem edges_route (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j : Fin n} (h : i ≠ j) :
    Route (edges A G {i, j}) (A (G.x i)) (A (G.x j)) := by
  rcases h.lt_or_gt with hl | hl
  · rw [edges_pair A G hl]
    exact draw_route A (G.corners i j h) (G.first i j h) (G.last i j h)
  · rw [Finset.pair_comm, edges_pair A G hl]
    exact (draw_route A (G.corners j i h.symm) (G.first j i h.symm) (G.last j i h.symm)).reverse

theorem draw_on (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j : Fin n} (h : i ≠ j) {e : Side}
    (he : e ∈ draw A (G.edge i j)) : e.On (A '' G.points) := by
  obtain ⟨s, hs, hp, hq⟩ := mem_draw he
  obtain ⟨h₁, h₂⟩ := mem_sides hs
  exact ⟨hp ▸ ⟨_, ⟨i, j, h, h₁⟩, rfl⟩, hq ▸ ⟨_, ⟨i, j, h, h₂⟩, rfl⟩⟩

theorem edges_draw (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j : Fin n} (h : i ≠ j) :
    ∃ k l, k ≠ l ∧ (k = i ∧ l = j ∨ k = j ∧ l = i) ∧ edges A G {i, j} = draw A (G.edge k l) := by
  rcases h.lt_or_gt with hl | hl
  · exact ⟨i, j, h, .inl ⟨rfl, rfl⟩, edges_pair A G hl⟩
  · exact ⟨j, i, h.symm, .inr ⟨rfl, rfl⟩, by rw [Finset.pair_comm, edges_pair A G hl]⟩

theorem edges_on (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j : Fin n} (h : i ≠ j) {e : Side}
    (he : e ∈ edges A G {i, j}) : e.On (A '' G.points) := by
  obtain ⟨k, l, hkl, -, hs⟩ := edges_draw A G h
  exact draw_on A G hkl (hs ▸ he)

theorem draw_disjoint (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j k l : Fin n}
    (h : [i, j, k, l].Nodup) {e f : Side} (he : e ∈ draw A (G.edge i j))
    (hf : f ∈ draw A (G.edge k l)) : Disjoint e.image f.image := by
  obtain ⟨s, hs, hp, hq⟩ := mem_draw he
  obtain ⟨t, ht, hp', hq'⟩ := mem_draw hf
  have im (u v : Space) : segment ℝ (A u) (A v) = A '' segment ℝ u v :=
    (image_segment ℝ A.toLinearMap.toAffineMap u v).symm
  rw [Side.image, Side.image, hp, hq, hp', hq', im, im, Set.disjoint_image_iff A.injective]
  exact G.disjoint i j k l h s t hs ht

theorem edges_disjoint (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) {i j k l : Fin n}
    (h : [i, j, k, l].Nodup) {e f : Side} (he : e ∈ edges A G {i, j}) (hf : f ∈ edges A G {k, l}) :
    Disjoint e.image f.image := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨a, b, hab, h₁, e₁⟩ := edges_draw A G (i := i) (j := j) h.1.1
  obtain ⟨c, d, hcd, h₂, e₂⟩ := edges_draw A G (i := k) (j := l) (by grind)
  rw [e₁] at he
  rw [e₂] at hf
  exact draw_disjoint A G (by simp; grind) he hf

/-- Sums over the drawn sides are sums over the given sides. -/
theorem draw_sum (A : Space ≃ₗ[ℝ] Space) {c : List Space} (h : c.IsChain (· ≠ ·)) (φ : Side → ZMod 2)
    (ψ : Space × Space → ZMod 2)
    (e : ∀ f ∈ draw A c, ∀ s ∈ sides c, f.p = A s.1 → f.q = A s.2 → φ f = ψ s) :
    ((draw A c).map φ).sum = ((sides c).map ψ).sum := by
  induction c with
  | nil => simp [draw, sides]
  | cons a c ih =>
    cases c with
    | nil => simp [draw, sides]
    | cons b c =>
      rw [List.isChain_cons_cons] at h
      have hs : sides (a :: b :: c) = (a, b) :: sides (b :: c) := rfl
      rw [draw_cons A h.1, hs] at e ⊢
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        e _ List.mem_cons_self _ List.mem_cons_self rfl rfl,
        ih h.2 fun f hf s hs' => e f (List.mem_cons_of_mem _ hf) s (List.mem_cons_of_mem _ hs')]

/-- The table of directed crossing counts of the edges in the other files. -/
noncomputable def counts (A : Space ≃ₗ[ℝ] Space) (G : PolygonalGraph n) : Link (Fin n) :=
  fun T U => crossings ((edges A G T).map flat.render) ((edges A G U).map flat.render)

theorem counts_eq {A : Space ≃ₗ[ℝ] Space} {G : PolygonalGraph n} (h : RegularView A G)
    {i j k l : Fin n} (hij : i < j) (hkl : k < l) (hn : [i, j, k, l].Nodup) :
    counts A G {i, j} {k, l} = ((sides (G.edge i j)).map fun s ↦ ((sides (G.edge k l)).map fun t ↦
      (overSign (A s.1) (A s.2) (A t.1) (A t.2) : ZMod 2)).sum).sum := by
  rw [counts, crossings, edges_pair A G hij, edges_pair A G hkl, List.map_map]
  apply draw_sum A (G.corners i j hij.ne)
  intro e he s hs hp hq
  rw [Function.comp_apply, List.map_map]
  apply draw_sum A (G.corners k l hkl.ne)
  intro f hf t ht hp' hq'
  rw [← hp, ← hq, ← hp', ← hq']
  exact (cross_eq h (draw_on A G hij.ne he) (draw_on A G hkl.ne hf)
    (draw_disjoint A G hn he hf)).symm

/-- A sum over the three pairs of a set of three vertices. -/
theorem sum_pairs {S : Finset (Fin n)} (h : S.card = 3) (F : Finset (Fin n) → ZMod 2) :
    ∑ i ∈ S, F (S.erase i) = ∑ e ∈ (S ×ˢ S).filter fun e ↦ e.1 < e.2, F {e.1, e.2} := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} := by
    let f := S.orderEmbOfFin h
    refine ⟨f 0, f 1, f 2, f.lt_iff_lt.mpr (by decide), f.lt_iff_lt.mpr (by decide), ?_⟩
    rw [← Finset.coe_inj, ← Finset.range_orderEmbOfFin S h]
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, f]
    simp [eq_comm]
  have hac := hab.trans hbc
  have e₁ : ({a, b, c} : Finset (Fin n)).erase a = {b, c} := by ext x; simp; grind
  have e₂ : ({a, b, c} : Finset (Fin n)).erase b = {a, c} := by ext x; simp; grind
  have e₃ : ({a, b, c} : Finset (Fin n)).erase c = {a, b} := by ext x; simp; grind
  have hf : ((({a, b, c} : Finset (Fin n)) ×ˢ ({a, b, c} : Finset (Fin n))).filter
      fun e ↦ e.1 < e.2) = {(b, c), (a, c), (a, b)} := by
    ext ⟨x, y⟩; simp; grind
  rw [hf, Finset.sum_insert (by simp; grind), Finset.sum_insert (by simp; grind),
    Finset.sum_singleton, Finset.sum_insert (by simp; grind), Finset.sum_insert (by simp; grind),
    Finset.sum_singleton, e₁, e₂, e₃]

theorem linking_eq {A : Space ≃ₗ[ℝ] Space} {G : PolygonalGraph n} (h : RegularView A G)
    {S T : Finset (Fin n)} (hS : S.card = 3) (hT : T.card = 3) (hd : Disjoint S T) :
    linking A G S T = link (counts A G) S T := by
  rw [link, sum_pairs hS fun P => ∑ j ∈ T, counts A G P (T.erase j), linking]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sum_pairs hT]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [Finset.mem_filter, Finset.mem_product] at he hf
  refine (counts_eq h he.2 hf.2 ?_).symm
  have h₁ := Finset.disjoint_left.mp hd he.1.1
  have h₂ := Finset.disjoint_left.mp hd he.1.2
  have := he.2.ne
  have := hf.2.ne
  simp; grind

/-- The coordinate change of a frame as a linear equivalence. -/
noncomputable def shear (F : Frame) : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.ofInjectiveEndo
    { toFun := F.apply
      map_add' := fun p q => by ext i; fin_cases i <;> simp [Frame.apply] <;> ring
      map_smul' := fun t p => by ext i; fin_cases i <;> simp [Frame.apply] <;> ring }
    F.injective

theorem shear_apply (F : Frame) (p : Space) : shear F p = F.apply p := rfl

theorem points_finite (G : PolygonalGraph n) : G.points.Finite := by
  have : G.points ⊆ ⋃ i, ⋃ j, {p | p ∈ G.edge i j} := by
    rintro p ⟨i, j, -, hp⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hp⟩⟩
  exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (G.edge i j).finite_toSet).subset this

theorem exists_view (G : PolygonalGraph n) : ∃ A : Space ≃ₗ[ℝ] Space, RegularView A G := by
  obtain ⟨F, h₁, h₂⟩ := Frame.exists_good _ (points_finite G)
  have hf : ∀ p q : Space, p ∈ G.points → q ∈ G.points → shear F p 0 = shear F q 0 → p = q :=
    fun p q hp hq e => h₁ hp hq e
  refine ⟨shear F, hf, fun p q r w hp hq hr hw e₀ e₁ => ?_⟩
  by_cases hpq : p = q
  · subst hpq
    rw [segment_same] at hw
    obtain rfl := hw
    exact hf _ _ hp hr e₀
  · exact h₂ p hp q hq hpq r hr w hw e₀ e₁

/-- See `Solution.lean`. -/
theorem linking_rank' (G : PolygonalGraph n) :
    (∃ A : Space ≃ₗ[ℝ] Space, RegularView A G) ∧ ∀ A : Space ≃ₗ[ℝ] Space, RegularView A G →
      ∃ U V : Finset (Fin n), Disjoint U V ∧ n ≤ 12 * (linkingMatrix A G U V).rank + 8 := by
  classical
  refine ⟨exists_view G, fun A h => ?_⟩
  have hb : n ≤ 12 * linkRank (link (counts A G)) + 8 := by
    have := polygon_rank_bound (fun i => vertex (flat.apply (A (G.x i))))
      (fun T => (edges A G T).map flat.render) ?_ ?_ ?_
    · rwa [Fintype.card_fin] at this
    · intro i j hij
      by_contra hne
      have hv {i j : Fin n} (hh : i ≠ j) : G.x i ∈ G.points :=
        ⟨i, j, hh, List.mem_of_mem_head? (G.first i j hh)⟩
      refine hne (G.injective (h.first _ _ (hv hne) (hv (Ne.symm hne)) ?_))
      simpa only [vertex, flat_apply] using hij
    · exact fun i j hij => (edges_route A G hij).project h.good fun e he => edges_on A G hij he
    · intro i j k l hn e he f hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
      have hn' := hn
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
      exact Frame.regular_pair h.good (edges_on A G hn'.1.1 hu) (edges_on A G (by grind) hv)
        (edges_disjoint A G hn hu hv)
  obtain ⟨U, -, hU⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun U : Finset (Fin n) => Finset.univ.sup fun V : Finset (Fin n) =>
      if Disjoint U V then
        (table (link (counts A G)) (fun t : Triangle U => t.val) (fun u : Triangle V => u.val)).rank
      else 0
  obtain ⟨V, -, hV⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun V : Finset (Fin n) => if Disjoint U V then
        (table (link (counts A G)) (fun t : Triangle U => t.val) (fun u : Triangle V => u.val)).rank
      else 0
  rw [linkRank, hU, hV] at hb
  by_cases hd : Disjoint U V
  · rw [ite_eq_left hd] at hb
    refine ⟨U, V, hd, ?_⟩
    have : linkingMatrix A G U V = table (link (counts A G)) (fun t : Triangle U => t.val)
        (fun u : Triangle V => u.val) := by
      ext S T
      exact linking_eq h S.2.1 T.2.1 (Finset.disjoint_of_subset_left S.2.2
        (Finset.disjoint_of_subset_right T.2.2 hd))
    rwa [this]
  · rw [ite_eq_right hd] at hb
    exact ⟨∅, ∅, Finset.disjoint_empty_left _, by omega⟩

end KnottedTours
