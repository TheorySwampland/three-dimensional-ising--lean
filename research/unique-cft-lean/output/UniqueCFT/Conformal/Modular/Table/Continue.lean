module

public import UniqueCFT.Conformal.Modular.Table.Tip
public import UniqueCFT.Geometry.RayCut.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every point of a discrete moving disk or a full positive arm is
spacelike to both ends of the infinitely continued lateral curves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Geometry.Wedge Geometry.RayCut Entropy.Pulse Set

variable {R h τ k a u : ℝ} (s : Speed R h τ k) {p : Point}

def stepMove (h τ k : ℝ) (i : ℤ) : Point → Point :=
  move (i * h) (mean τ k * (i * h)) (mean τ k * (i * h) ^ 2)

theorem stepMove_comp (h τ k : ℝ) (i j : ℤ) (p : Point) :
    stepMove h τ k i (stepMove h τ k j p) = stepMove h τ k (i+j) p := by
  rw [stepMove, stepMove, stepMove, move_comp, Int.cast_add]
  congr 1 <;> ring

@[simp] theorem stepMove_zero (h τ k : ℝ) (p : Point) : stepMove h τ k 0 p = p := by
  simp [stepMove, move_zero]

theorem stepMove_tip (hh : 0 < h) (i : ℤ) (t : ℝ) :
    stepMove h τ k i (tip R h τ k t u) = tip R h τ k (i*h + t) u := by
  have he : Int.fract (((i : ℝ) * h + t) / h) = Int.fract (t / h) := by
    rw [add_div, mul_div_cancel_right₀ _ hh.ne', Int.fract_intCast_add]
  simp only [stepMove, tip, cap_eq_move, orient_true, move_comp, bend, drift, he]
  congr 1 <;> ring

theorem stepMove_space (hh : 0 < h) (i : ℤ) (t : ℝ)
    (hp : ∀ a, spacelike p (tip R h τ k a u)) :
    spacelike (stepMove h τ k i p) (tip R h τ k t u) := by
  have he := (move_spacelike ((i : ℝ) * h) (mean τ k * (i*h)) (mean τ k * (i*h)^2)
    _ _).mpr (hp (t - i*h))
  change spacelike (stepMove h τ k i p) (stepMove h τ k i _) at he
  rwa [stepMove_tip hh, add_sub_cancel] at he

include s

theorem disk_tip (hp : p ∈ disk R) (hu : u = R ∨ u = -R) (a : ℝ) :
    spacelike p (tip R h τ k a u) := by
  obtain ⟨hv,hx,hr⟩ := mem_disk_iff.mp hp
  by_cases ha : a = 0
  · subst a
    have h₀ : bend h τ k 0 = 0 := by simpa using bend_end k 0 s.step s.shoulder s.short
    have h₁ : drift h τ k 0 = 0 := by simpa using drift_end k 0 s.step s.shoulder s.short
    rw [tip, cap_eq_move, orient_true, orient_true, h₀, h₁, move_zero]
    exact hr _ u (pole_mem s.radius hu)
  let i := decide (0 < a)
  have hs : width R u < orient i (tip R h τ k a u).2.1 := by
    rw [pole_width hu]
    have hq := tip_sign s ha hu
    rcases lt_or_gt_of_ne ha with h | h
    · rw [show i = false from decide_eq_false (not_lt.mpr h.le), orient_false]
      exact neg_pos.mpr (neg_of_mul_pos_right hq h.le)
    · rw [show i = true from decide_eq_true h, orient_true]
      exact pos_of_mul_pos_right hq h.le
  exact spacelike_symm (rim_separates (p := tip R h τ k a u) (pole_mem s.radius hu)
    (abs_le.mp hv.le) hs ((show orient i p.2.1 ≤ |p.2.1| from by
      cases i; exact neg_le_abs _; exact le_abs_self _).trans_lt hx)
    (tip_rim s ha hu i) (hr i))

theorem arm_tip {m : ℕ} (hm : 0 < m)
    (hp : p ∈ pulseArm R (m*h) h τ k true) (hu : u = R ∨ u = -R) (a : ℝ) :
    spacelike p (tip R h τ k a u) := by
  have he : p ∈ rawArm R (m*h) true (bend h τ k) (drift h τ k) := interior_subset hp
  have hL := mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) s.step
  rcases lt_or_ge a 0 with ha | ha
  · have hs := neg_of_mul_pos_right (tip_sign s ha.ne hu) ha.le
    have hx : orient true (tip R h τ k a u).2.1 < width R u := hs.trans_eq (pole_width hu).symm
    exact he.1.separate (y := tip R h τ k a u)
      (pole_mem s.radius hu) hx (tip_rim s ha.ne hu true)
  rcases le_or_gt a (m*h) with hl | hl
  · have hz : (u, a / (m*h)) ∈ boundary R :=
      Or.inr ⟨hu.symm, div_nonneg ha hL.le, (div_le_one hL).mpr hl⟩
    simpa only [tip, div_mul_cancel₀ _ hL.ne'] using he.2.2 _ hz
  let q := move (-(m*h)) (-bend h τ k (m*h))
    (2 * bend h τ k (m*h) * (m*h) - drift h τ k (m*h)) p
  have hq : move (m*h) (bend h τ k (m*h)) (drift h τ k (m*h)) q = p :=
    move_right_inv _ _ _ _
  have hq' : stepMove h τ k m q = p := by
    rw [bend_end k _ s.step s.shoulder s.short, drift_end k _ s.step s.shoulder s.short] at hq
    simpa only [stepMove, Int.cast_natCast] using hq
  have hqt : orient true q.2.1 < width R q.2.2 := by
    have hb := he.2.1
    simp only [q, move, orient_true] at hb ⊢
    linarith only [hb]
  have hqr (v : ℝ) (hv : v ∈ Icc (-R) R) : spacelike q (rim R true v) := by
    apply (move_spacelike (m*h) (bend h τ k (m*h)) (drift h τ k (m*h)) _ _).mp
    rw [hq]
    simpa only [one_mul, cap_eq_move, orient_true] using he.2.2 (v,1) (Or.inl ⟨hv,rfl⟩)
  have hb := sub_pos.mpr hl
  have hx : width R u < orient true (tip R h τ k (a - m*h) u).2.1 :=
    (pole_width hu).trans_lt (pos_of_mul_pos_right (tip_sign s hb.ne' hu) hb.le)
  have hqv : q.2.2 ∈ Icc (-R) R := abs_le.mp he.1.1.le
  have hs := spacelike_symm (rim_separates (p := tip R h τ k (a - m*h) u)
    (pole_mem s.radius hu) hqv hx hqt (tip_rim s hb.ne' hu true) hqr)
  have ht : spacelike (stepMove h τ k m q) (stepMove h τ k m (tip R h τ k (a - m*h) u)) :=
    (move_spacelike _ _ _ _ _).mpr hs
  rwa [hq', stepMove_tip s.step, Int.cast_natCast, add_sub_cancel] at ht

end UniqueCFT.Modular.Table
end
