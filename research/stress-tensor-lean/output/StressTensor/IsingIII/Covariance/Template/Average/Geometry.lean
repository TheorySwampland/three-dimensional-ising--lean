module

public import StressTensor.IsingIII.Covariance.Template.Average.Basic
public import NonzeroQFT.SelectionMMS
import Mathlib.Tactic.Positivity

/-! A window only moves the original lattice argument by a controlled
multiple of its length. Bounds on that neighborhood survive averaging. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Average

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)

/-- Lattice budget per unit length of an averaging window. -/
def reach (v : List Site) : ℕ := (v.map latticeRadius).sum

theorem radius_add (x y : Site) :
    latticeRadius (x + y) ≤ latticeRadius x + latticeRadius y := by
  refine Finset.sup_le_iff.mpr fun i hi => (Int.natAbs_add_le _ _).trans ?_
  exact Nat.add_le_add (Finset.le_sup (f := fun j => (x j).natAbs) hi)
    (Finset.le_sup (f := fun j => (y j).natAbs) hi)

theorem radius_neg (x : Site) : latticeRadius (-x) = latticeRadius x := by
  simp only [latticeRadius, Pi.neg_apply, Int.natAbs_neg]

theorem radius_step {i n : ℕ} (hi : i ≤ n) (d : Site) :
    latticeRadius (i • d) ≤ latticeRadius d * n := by
  refine Finset.sup_le_iff.mpr ?_
  intro j hj
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_comm i]
  exact Nat.mul_le_mul (Finset.le_sup (f := fun k => (d k).natAbs) hj) hi

theorem far_add {R S n : ℕ} {x y : Site} (hx : (R + S) * n ≤ latticeRadius x)
    (hy : latticeRadius y ≤ S * n) : R * n ≤ latticeRadius (x + y) := by
  have h := radius_add (x + y) (-y)
  rw [add_neg_cancel_right, radius_neg] at h
  rw [add_mul] at hx
  exact Nat.le_of_add_le_add_right (hx.trans (h.trans (Nat.add_le_add_left hy _)))

variable {f g : Site → ℝ} {n : ℕ} {x : Site} {b : ℝ}

theorem window_mono (v : List Site)
    (h : ∀ y, latticeRadius y ≤ reach v * n → f (x + y) ≤ g (x + y)) :
    window v n f x ≤ window v n g x := by
  induction v generalizing x with
  | nil =>
    change f x ≤ g x
    have hz : latticeRadius (0 : Site) = 0 := latticeRadius_eq_zero.mpr rfl
    simpa only [add_zero] using h 0 (hz.le.trans (Nat.zero_le _))
  | cons d v ih =>
    change line d n (window v n f) x ≤ line d n (window v n g) x
    unfold line
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => ih fun y hy => ?_)
      (Nat.cast_nonneg n)
    rw [add_assoc]
    apply h
    have he : reach (d :: v) = latticeRadius d + reach v := by simp [reach]
    rw [he, add_mul]
    exact (radius_add _ _).trans (Nat.add_le_add (radius_step (Finset.mem_range.mp hi).le d) hy)

theorem window_const (v : List Site) (hn : 0 < n) (c : ℝ) :
    window v n (fun _ => c) = fun _ => c := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    change line d n (window v n (fun _ => c)) = _
    rw [ih]
    funext x
    simp only [line, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c (by positivity)

theorem le_window (v : List Site) (hn : 0 < n)
    (h : ∀ y, latticeRadius y ≤ reach v * n → b ≤ f (x + y)) :
    b ≤ window v n f x := by
  simpa only [window_const v hn] using window_mono (x := x) (f := fun _ => b) v h

theorem abs_window_le (v : List Site) (hn : 0 < n)
    (h : ∀ y, latticeRadius y ≤ reach v * n → |f (x + y)| ≤ b) :
    |window v n f x| ≤ b := by
  refine abs_le.mpr ⟨le_window v hn (fun y hy => (abs_le.mp (h y hy)).1), ?_⟩
  simpa only [window_const v hn] using
    window_mono (x := x) (f := f) (g := fun _ => b) v fun y hy => (abs_le.mp (h y hy)).2

end StressTensor.IsingIII.Covariance.Template.Average
end
