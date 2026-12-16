module

public import UniqueCFT.Lattice.Narrow.Union
public import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed planar square grid near a bounded set. The square labels are
chosen before any mesh or retreat width. A half-open convention makes the
labels unambiguous at every grid line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Set Bornology

/-- Bulk positions use the maximum norm. -/
abbrev Space := Fin 3 → ℝ

/-- The physical time-zero inclusion. -/
def lift (z : ℂ) : Space := ![0, z.re, z.im]

/-- Lower-corner indices at grid spacing l. -/
def index (l : ℝ) (z : ℂ) : PlaneSite := ![⌊z.re / l⌋, ⌊z.im / l⌋]

def center (l : ℝ) (i : PlaneSite) : ℂ :=
  ⟨(i 0 + 1 / 2 : ℝ) * l, (i 1 + 1 / 2 : ℝ) * l⟩

variable {l η : ℝ} {U : Set ℂ} {i j : PlaneSite}

theorem index_finite (hU : IsBounded U) (hl : 0 < l) :
    (index l '' U).Finite := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  refine (finite_Icc (fun _ : Fin 2 => ⌊-R / l⌋) (fun _ : Fin 2 => ⌊R / l⌋)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have ha := abs_le.mp ((Complex.abs_re_le_norm z).trans (hR z hz))
  have hb := abs_le.mp ((Complex.abs_im_le_norm z).trans (hR z hz))
  constructor
  · intro k
    fin_cases k
    · exact Int.floor_mono (div_le_div_of_nonneg_right ha.1 hl.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right hb.1 hl.le)
  · intro k
    fin_cases k
    · exact Int.floor_mono (div_le_div_of_nonneg_right ha.2 hl.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right hb.2 hl.le)

/-- Exactly the cells that meet U, with no regularity assumption on U. -/
def cells (hU : IsBounded U) (hl : 0 < l) : Finset PlaneSite := (index_finite hU hl).toFinset

theorem mem_cells (hU : IsBounded U) (hl : 0 < l) :
    i ∈ cells hU hl ↔ ∃ z ∈ U, index l z = i :=
  (index_finite hU hl).mem_toFinset

theorem dist_lift_le {z w : ℂ} {R : ℝ} (hr : 0 ≤ R) :
    dist (lift z) (lift w) ≤ R ↔ |z.re - w.re| ≤ R ∧ |z.im - w.im| ≤ R := by
  rw [dist_pi_le_iff hr]
  constructor
  · intro h
    exact ⟨by simpa [lift, Real.dist_eq] using h 1, by simpa [lift, Real.dist_eq] using h 2⟩
  · intro h k
    fin_cases k
    · simpa [lift] using hr
    · simpa [lift, Real.dist_eq] using h.1
    · simpa [lift, Real.dist_eq] using h.2

private theorem coord_center (hl : 0 < l) (x : ℝ) :
    |x - (⌊x / l⌋ + 1 / 2 : ℝ) * l| ≤ l / 2 := by
  have ha := (le_div_iff₀ hl).mp (Int.floor_le (x / l))
  have hb := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (x / l))
  rw [abs_le]
  constructor <;> linarith

theorem dist_index (hl : 0 < l) (z : ℂ) :
    dist (lift z) (lift (center l (index l z))) ≤ l / 2 :=
  (dist_lift_le (half_pos hl).le).mpr ⟨coord_center hl z.re, coord_center hl z.im⟩

private theorem coord_separated {m n : ℤ} (hl : 0 < l) (h : m ≠ n) :
    l ≤ |(m + 1 / 2 : ℝ) * l - (n + 1 / 2 : ℝ) * l| := by
  rw [← sub_mul, add_sub_add_right_eq_sub, ← Int.cast_sub, abs_mul, abs_of_pos hl]
  have he : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |m - n| by have := abs_pos.mpr (sub_ne_zero.mpr h); omega)
  exact le_mul_of_one_le_left hl.le he

theorem centers_separated (hl : 0 < l) (h : i ≠ j) :
    l ≤ dist (lift (center l i)) (lift (center l j)) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  have hd := (dist_lift_le (dist_nonneg (x := lift (center l i))
    (y := lift (center l j)))).mp le_rfl
  fin_cases k
  · exact (coord_separated hl hk).trans hd.1
  · exact (coord_separated hl hk).trans hd.2

end UniqueCFT.Narrow.Germ
end
