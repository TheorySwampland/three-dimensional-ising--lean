module

public import QFTModel.Ising3D.Definition

/-! Finite averages along arbitrary lattice vectors. A matched direction
turns an exact difference into two endpoint values divided by the length. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Average

open Filter QFTModel.Ising3D

/-- Uniform average over n consecutive translates by d. -/
def line (d : Site) (n : ℕ) (f : Site → ℝ) (x : Site) : ℝ :=
  (∑ i ∈ Finset.range n, f (x + i • d)) / n

/-- Repeating a direction is allowed. This pays for repeated differences. -/
def window (v : List Site) (n : ℕ) (f : Site → ℝ) : Site → ℝ :=
  v.foldr (fun d g => line d n g) f

theorem line_comm (d e : Site) (n : ℕ) (f : Site → ℝ) :
    line d n (line e n f) = line e n (line d n f) := by
  funext x
  simp only [line, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [add_right_comm x]

theorem window_append (u v : List Site) (n : ℕ) (f : Site → ℝ) :
    window (u ++ v) n f = window u n (window v n f) := by
  simp only [window, List.foldr_append]

theorem window_line (v : List Site) (d : Site) (n : ℕ) (f : Site → ℝ) :
    window v n (line d n f) = line d n (window v n f) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    change line e n (window v n (line d n f)) = line d n (line e n (window v n f))
    rw [ih, line_comm]

theorem window_comm (u v : List Site) (n : ℕ) (f : Site → ℝ) :
    window u n (window v n f) = window v n (window u n f) := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    change line d n (window u n (window v n f)) = window v n (line d n (window u n f))
    rw [ih, window_line]

theorem window_add (v : List Site) (n : ℕ) (f g : Site → ℝ) :
    window v n (fun x => f x + g x) = fun x => window v n f x + window v n g x := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    funext x
    change line d n (window v n (fun z => f z + g z)) x =
      line d n (window v n f) x + line d n (window v n g) x
    simp only [ih, line, Finset.sum_add_distrib, add_div]

theorem window_scale (v : List Site) (n : ℕ) (c : ℝ) (f : Site → ℝ) :
    window v n (fun x => c * f x) = fun x => c * window v n f x := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    funext x
    change line d n (window v n (fun z => c * f z)) x = c * line d n (window v n f) x
    simp only [ih, line, ← Finset.mul_sum, mul_div_assoc]

theorem window_shift (v : List Site) (n : ℕ) (d : Site) (f : Site → ℝ) :
    window v n (fun x => f (x + d)) = fun x => window v n f (x + d) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    funext x
    change line e n (window v n (fun z => f (z + d))) x = line e n (window v n f) (x + d)
    rw [ih]
    simp only [line, add_right_comm x d]

/-- Telescoping is exact at every integer scale, even for a long or
nonprimitive direction. -/
theorem window_diff (d : Site) (v : List Site) (n : ℕ) (f : Site → ℝ) (x : Site) :
    window (d :: v) n (fun z => f (z + d) - f z) x =
      (window v n f (x + n • d) - window v n f x) / n := by
  have he : (fun z => f (z + d) - f z) = fun z => f (z + d) + -1 * f z := by
    simp only [neg_one_mul, sub_eq_add_neg]
  change line d n (window v n (fun z => f (z + d) - f z)) x = _
  rw [he, window_add, window_shift, window_scale, line]
  have h := Finset.sum_range_sub (fun i => window v n f (x + i • d)) n
  simp only [succ_nsmul, ← add_assoc, zero_smul, add_zero] at h
  simp only [neg_one_mul, ← sub_eq_add_neg, h]

end StressTensor.IsingIII.Covariance.Template.Average
end
