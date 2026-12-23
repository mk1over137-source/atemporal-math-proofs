/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Weighted binary loss, following the elementary argument of reviewer 04.
-/

@[expose] public section

namespace ThreeLabel.Binary

noncomputable section

/-- AM–GM with the geometric mean given by a fourth-power identity. -/
theorem four_amgm {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hprod : z ^ 4 = a * b * c * d) : 4 * z ≤ a + b + c + d := by
  have hab : 4 * a * b ≤ (a + b) ^ 2 := by linarith only [sq_nonneg (a - b)]
  have hcd : 4 * c * d ≤ (c + d) ^ 2 := by linarith only [sq_nonneg (c - d)]
  have h : 4 * z ^ 2 ≤ (a + b) * (c + d) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (4 * z ^ 2) ^ 2 = 16 * z ^ 4 := by ring
      _ = (4 * a * b) * (4 * c * d) := by rw [hprod]; ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := mul_le_mul hab hcd (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [h, sq_nonneg (a + b - (c + d))]

/-- The empty set and the three two-element sets. The pairs of real
factors on the legs are (a, b), (c, d), (e, f), in lower/upper order. -/
theorem even_amgm {m a b c d e f : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    4 * m * Real.sqrt (a * b * c * d * e * f) ≤
      m ^ 4 * (a * c * e) + b * d * e + b * c * f + a * d * f := by
  rw [mul_assoc 4 m]
  apply four_amgm <;> try positivity
  rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (Real.sqrt _),
    Real.sq_sqrt (by positivity)]
  ring

/-- The full set and the three singletons. -/
theorem odd_amgm {m a b c d e f : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    4 * m ^ 3 * Real.sqrt (a * b * c * d * e * f) ≤
      b * d * f + m ^ 4 * (b * c * e) + m ^ 4 * (a * d * e) + m ^ 4 * (a * c * f) := by
  rw [mul_assoc 4 (m ^ 3)]
  apply four_amgm <;> try positivity
  rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (Real.sqrt _),
    Real.sq_sqrt (by positivity)]
  ring

/-- The four terms a_J for |J| at most one. -/
def lowerMass (a b c d e f : ℝ) : ℝ := a * c * e + b * c * e + a * d * e + a * c * f

/-- The weighted loss inequality, allowing zeros in every probability pair. -/
theorem weighted_loss {m a b c d e f : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hab : a + b = 1) (hcd : c + d = 1) (hef : e + f = 1) :
    m ^ 2 / (1 + m ^ 2) ≤ m ^ 2 * lowerMass a b c d e f + 1 - lowerMass a b c d e f -
      4 * m * Real.sqrt (a * b * c * d * e * f) := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + m ^ 2)).mpr
  have hsum : (a + b) * (c + d) * (e + f) = 1 := by rw [hab, hcd, hef, one_mul, one_mul]
  unfold lowerMass
  linarith only [hsum, even_amgm hm ha hb hc hd he hf, odd_amgm hm ha hb hc hd he hf]

/-- The other support pattern loses an entire slice. -/
theorem whole_slice (m : ℝ) : m ^ 2 / (1 + m ^ 2) ≤ min 1 (m ^ 2) := by
  apply le_min <;> apply (div_le_iff₀ (by positivity : 0 < 1 + m ^ 2)).mpr
  · linarith only
  · linarith only [sq_nonneg (m ^ 2)]

open scoped ComplexConjugate

/-- Exactly the row identities needed from a binary unitary with rows (x, y), (z, w). -/
structure Leg where
  /-- Upper left matrix entry. -/
  x : ℂ
  /-- Upper right matrix entry. -/
  y : ℂ
  /-- Lower left matrix entry. -/
  z : ℂ
  /-- Lower right matrix entry. -/
  w : ℂ
  total : ‖x‖ ^ 2 + ‖z‖ ^ 2 = 1
  swap₁ : ‖y‖ = ‖z‖
  swap₂ : ‖w‖ = ‖x‖
  orth : z * conj w = -(x * conj y)

/-- Mass of one transformed coordinate. -/
def entry (α x y u v r s : ℂ) : ℝ := ‖α * (x * u * r) + y * v * s‖ ^ 2

/-- Separate both squared moduli and the real interference term in one cell. -/
theorem expand_entry (α x y u v r s : ℂ) :
    entry α x y u v r s =
    ‖α‖ ^ 2 * (‖x‖ ^ 2 * ‖u‖ ^ 2 * ‖r‖ ^ 2) + ‖y‖ ^ 2 * ‖v‖ ^ 2 * ‖s‖ ^ 2 +
      2 * (α * (x * conj y) * (u * conj v) * (r * conj s)).re := by
  unfold entry
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  simp only [Complex.normSq_eq_norm_sq, map_mul]
  rw [show α * (x * u * r) * (conj y * conj v * conj s) =
    α * (x * conj y) * (u * conj v) * (r * conj s) by ring]

/-- Lower bound on the sum of the four individual coordinate masses, with
the interference terms derived from the three column orthogonality equations. -/
theorem four_entries (α : ℂ) (U V W : Leg) :
    ‖α‖ ^ 2 / (1 + ‖α‖ ^ 2) ≤
      entry α U.x U.y V.x V.y W.x W.y +
      entry α U.z U.w V.x V.y W.x W.y +
      entry α U.x U.y V.z V.w W.x W.y +
      entry α U.x U.y V.x V.y W.z W.w := by
  refine (weighted_loss (norm_nonneg α) (sq_nonneg ‖U.x‖) (sq_nonneg ‖U.z‖)
    (sq_nonneg ‖V.x‖) (sq_nonneg ‖V.z‖) (sq_nonneg ‖W.x‖) (sq_nonneg ‖W.z‖)
    U.total V.total W.total).trans ?_
  have hbound : (α * (U.x * conj U.y) * (V.x * conj V.y) * (W.x * conj W.y)).re ≤
      ‖α‖ * Real.sqrt (‖U.x‖ ^ 2 * ‖U.z‖ ^ 2 * ‖V.x‖ ^ 2 * ‖V.z‖ ^ 2 * ‖W.x‖ ^ 2 * ‖W.z‖ ^ 2) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj, Leg.swap₁]
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, Real.sqrt_sq (by positivity)]
    ring
  have hone : (‖U.x‖ ^ 2 + ‖U.z‖ ^ 2) * (‖V.x‖ ^ 2 + ‖V.z‖ ^ 2) *
      (‖W.x‖ ^ 2 + ‖W.z‖ ^ 2) = 1 := by rw [U.total, V.total, W.total, one_mul, one_mul]
  simp only [expand_entry, Leg.swap₁, Leg.swap₂, Leg.orth, mul_neg, neg_mul, Complex.neg_re,
    lowerMass]
  linarith only [hone, hbound]

end

end ThreeLabel.Binary
