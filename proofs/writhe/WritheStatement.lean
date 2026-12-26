-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import WritheCorollaries
public import WritheLaw

/-!
# Means over links without quotients

The means in `WritheModel` are sums over finite sets of words. Here they are shown to agree with the
means over the quotient type `TwoBridgeLink`, for which the theorems are proved.
-/

@[expose] public section

namespace Writhe

open Filter Topology MeasureTheory ProbabilityTheory

/-- The words that represent a link. -/
def TwoBridgeLink.words {c : ℕ} : TwoBridgeLink c → Finset Word :=
  Quotient.lift (fun w : {w // w ∈ W (c - 2)} =>
    (W (c - 2)).filter fun w' => Schubert (twoBridge w.1) (twoBridge w')) (by
    intro w w' h
    have h' : Schubert (twoBridge w) (twoBridge w') := h
    ext v
    simp only [Finset.mem_filter]
    refine and_congr_right fun hv => ?_
    exact ⟨fun h1 => (schubertSetoid _).trans ((schubertSetoid _).symm h) (c := ⟨v, hv⟩) h1,
      fun h1 => (schubertSetoid _).trans h (c := ⟨v, hv⟩) h1⟩)

theorem TwoBridgeLink.words_injective {c : ℕ} : Function.Injective (words (c := c)) := by
  intro L L' h
  induction L using Quotient.inductionOn with
  | h w =>
  induction L' using Quotient.inductionOn with
  | h w' =>
  refine Quotient.sound ?_
  have h1 : w'.1 ∈ words (⟦w'⟧ : TwoBridgeLink c) :=
    Finset.mem_filter.2 ⟨w'.2, (schubertSetoid _).refl w'⟩
  rw [← h] at h1
  exact (Finset.mem_filter.1 h1).2

theorem links_eq (c : ℕ) :
    links c = (Finset.univ : Finset (TwoBridgeLink c)).image TwoBridgeLink.words := by
  ext C
  simp only [links, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟦⟨w, hw⟩⟧, rfl⟩
  · rintro ⟨L, rfl⟩
    induction L using Quotient.inductionOn with
    | h w => exact ⟨w.1, w.2, rfl⟩

theorem TwoBridgeLink.sum_words {c : ℕ} (f : ℤ → ℤ → ℤ → ℝ) (L : TwoBridgeLink c) :
    (∑ w ∈ L.words, ∑ s, f (selfSum w s) (average w) (linking w s)) / (2 * L.words.card)
      = L.mean f := by
  induction L using Quotient.inductionOn with
  | h w =>
  have h1 : ∀ v ∈ words (⟦w⟧ : TwoBridgeLink c),
      ∑ s, f (selfSum v s) (average v) (linking v s)
        = ∑ s, f (selfSum w.1 s) (average w.1) (linking w.1 s) := by
    intro v hv
    rcases (schubert_iff _ _).1 (Finset.mem_filter.1 hv).2 with rfl | rfl
    · rfl
    · exact sum_reverse f _ (mem_W.1 w.2).2
  have h2 : 0 < (words (⟦w⟧ : TwoBridgeLink c)).card :=
    Finset.card_pos.2 ⟨w.1, Finset.mem_filter.2 ⟨w.2, (schubertSetoid _).refl w⟩⟩
  have h3 : ((words (⟦w⟧ : TwoBridgeLink c)).card : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  change _ = (∑ s, f (selfSum w.1 s) (average w.1) (linking w.1 s)) / 2
  field_simp

theorem mean_eq_linkMean (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : mean f c = linkMean f c := by
  rw [mean, linkMean, links_eq, Finset.sum_image fun _ _ _ _ h => TwoBridgeLink.words_injective h,
    Finset.card_image_of_injective _ TwoBridgeLink.words_injective, Finset.card_univ]
  simp only [TwoBridgeLink.sum_words]

theorem prob_eq_linkProb (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)] (c : ℕ) :
    prob P c = linkProb P c := by
  rw [prob, mean_eq_linkMean, linkProb_eq_mean]

/-- For `c ≥ 4` there are links with `c` crossings, and `prob` has total mass one. -/
theorem mass_one (c : ℕ) (hc : 4 ≤ c) :
    (links c).Nonempty ∧ prob (fun _ _ _ => True) c = 1 := by
  have h0 : (links c).Nonempty := by
    have h1 := two_pow_le_card (c := c) (by omega)
    have h2 : (0 : ℝ) < 2 ^ (c - 2) := by positivity
    have h3 : (0 : ℝ) < (W (c - 2)).card := by linarith
    exact (Finset.card_pos.1 (by exact_mod_cast h3)).image _
  refine ⟨h0, ?_⟩
  have h1 : ∀ C ∈ links c, (∑ w ∈ C, ∑ _s : Bool, (1 : ℝ)) / (2 * C.card) = 1 := by
    intro C hC
    have h2 : 0 < C.card := by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hC
      exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, (schubert_iff w w).2 (Or.inl rfl)⟩⟩
    have h3 : (C.card : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have h2 : ((links c).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h0).ne'
  simp only [prob, mean, ite_true]
  rw [Finset.sum_congr rfl h1]
  simp [h2]

theorem variance_eq_linkVar (f : ℤ → ℤ → ℤ → ℝ) (c : ℕ) : variance f c = linkVar f c := by
  simp only [variance, linkVar, mean_eq_linkMean]

end Writhe
