module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiReduction

@[expose] public section

/-! §4. The three distance thresholds at flags of supporting planes.
Everything is normalized to centre zero, radius one. The centroid
identity is expanded for two, three, and four points only. -/
open LiebOxford
noncomputable section
namespace YongLi

/-- A neighbour defining an active supporting plane. -/
structure Active (y x : R3) (a : ℝ) : Prop where
  pos : 0 < a
  unit : 2 ≤ ‖x‖
  sep : 2*a ≤ ‖x‖
  plane : 2 * inner ℝ y x = ‖x‖^2 -
    (if a ≤ 1 then (‖x‖/(1+a))^2 * (a^2-1) else 3/2*(a^2-1))

/-- Bound an active plane’s contribution to the squared-distance comparison. -/
theorem active_term {y x : R3} {a n : ℝ} (h : Active y x a) (hn : 2 ≤ n) (hn' : n ≤ 4) :
    4 + n*(‖y-x‖^2-‖y‖^2) ≤ ‖x‖^2 + 2*(n-2)*(a^2-1) := by
  obtain ⟨ha,hx,hd,hp⟩ := h
  rw [norm_sub_sq_real,hp]
  by_cases he : a ≤ 1
  · rw [ite_eq_left he]
    have hu : 1 ≤ ‖x‖/(1+a) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hv : a^2 - 1 ≤ 0 := by nlinarith
    have hw : 2*(n-2) ≤ n*(‖x‖/(1+a))^2 := by
      have ht : 1 ≤ (‖x‖/(1+a))^2 := by nlinarith
      nlinarith
    linarith only [mul_le_mul_of_nonpos_right hw hv, show 4 ≤ ‖x‖^2 by nlinarith]
  · rw [ite_eq_right he]
    have hv : 0 ≤ a^2-1 := by nlinarith
    linarith only [show (2*a)^2 ≤ ‖x‖^2 by nlinarith,
      mul_nonneg (show 0 ≤ n by linarith) hv]

/-- Separation by twice the larger radius bounds the sum of the squared radii. -/
theorem edge_pair {x z : R3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2*max a b ≤ ‖x-z‖) : 2*(a^2+b^2) ≤ ‖x-z‖^2 := by
  have h1 : 2*a ≤ ‖x-z‖ := by linarith [le_max_left a b]
  have h2 : 2*b ≤ ‖x-z‖ := by linarith [le_max_right a b]
  nlinarith

/-- A point on one active plane has squared norm at least one. -/
theorem facet_distance {y x : R3} {a : ℝ}
    (hx : Active y x a)
    : 1 ≤ ‖y‖^2 := by
  have E : 0 ≤ 2*(‖y‖^2+‖y-x‖^2) -
      (‖x‖^2) := by
    have E0 := sq_nonneg ‖(2:ℝ) • y - x‖
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at E0 ⊢
    simp only [real_inner_comm] at E0 ⊢
    linarith only [E0]
  linarith only [E,
    active_term (n:=2) hx (by norm_num) (by norm_num)]

/-- Two active planes with separated sites force squared norm at least 4/3. -/
theorem edge_distance {y x z : R3} {a b : ℝ}
    (hx : Active y x a) (hz : Active y z b)
    (hxz : 2*max a b ≤ ‖x-z‖)
    : 4/3 ≤ ‖y‖^2 := by
  have E : 0 ≤ 3*(‖y‖^2+‖y-x‖^2+‖y-z‖^2) -
      (‖x‖^2+‖z‖^2+‖x-z‖^2) := by
    have E0 := sq_nonneg ‖(3:ℝ) • y - x - z‖
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at E0 ⊢
    simp only [real_inner_comm] at E0 ⊢
    linarith only [E0]
  linarith only [E,
    active_term (n:=3) hx (by norm_num) (by norm_num),
    active_term (n:=3) hz (by norm_num) (by norm_num),
    edge_pair hx.pos hz.pos hxz]

/-- Three active planes with pairwise separated sites force squared norm at least 3/2. -/
theorem vertex_distance {y x z w : R3} {a b c : ℝ}
    (hx : Active y x a) (hz : Active y z b) (hw : Active y w c)
    (hxz : 2*max a b ≤ ‖x-z‖)
    (hxw : 2*max a c ≤ ‖x-w‖)
    (hzw : 2*max b c ≤ ‖z-w‖)
    : 3/2 ≤ ‖y‖^2 := by
  have E : 0 ≤ 4*(‖y‖^2+‖y-x‖^2+‖y-z‖^2+‖y-w‖^2) -
      (‖x‖^2+‖z‖^2+‖w‖^2+‖x-z‖^2+‖x-w‖^2+‖z-w‖^2) := by
    have E0 := sq_nonneg ‖(4:ℝ) • y - x - z - w‖
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at E0 ⊢
    simp only [real_inner_comm] at E0 ⊢
    linarith only [E0]
  linarith only [E,
    active_term (n:=4) hx (by norm_num) (by norm_num),
    active_term (n:=4) hz (by norm_num) (by norm_num),
    active_term (n:=4) hw (by norm_num) (by norm_num),
    edge_pair hx.pos hz.pos hxz,
    edge_pair hx.pos hw.pos hxw,
    edge_pair hz.pos hw.pos hzw]

end YongLi
