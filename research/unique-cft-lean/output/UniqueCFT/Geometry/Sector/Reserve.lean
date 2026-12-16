module

public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common open exterior of two finite arms, independent of their speed.
The first null coordinate need not be bounded near the two endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge Pulse Set

def reserve (R L : ℝ) : Set Point :=
  {y | |y.1| < R ∧ |y.2.2| < R ∧ 4 * (R + 2 * L) < y.2.1}

theorem reserve_open (R L : ℝ) : IsOpen (reserve R L) := by
  simp only [reserve, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)

variable {R L k : ℝ} {i : Bool} {p y : Point}

theorem reserve_nonempty (hR : 0 < R) (L : ℝ) : (reserve R L).Nonempty := by
  exact ⟨(0,4 * (R + 2 * L) + 1,0), by simpa only [abs_zero] using hR,
    by simpa only [abs_zero] using hR, lt_add_one _⟩

private theorem lateral (hR : 0 < R) (hL : 0 ≤ L) (hy : y ∈ reserve R L)
    (hx : p.2.1 ≤ R + 2 * L) :
    p.2.1 ^ 2 + 4 * R ^ 2 < (p.2.1 - y.2.1) ^ 2 := by
  have h : 4 * R < y.2.1 := by linarith only [hy.2.2, hL]
  have hh : 2 * R < y.2.1 - 2 * p.2.1 := by linarith only [hy.2.2, hx, hL]
  linarith only [mul_lt_mul_of_pos_right h (show 0 < 2 * R by positivity),
    mul_lt_mul_of_pos_left hh (by linarith only [h,hR] : 0 < y.2.1), sq_nonneg R]

private theorem reserve_separate (hR : 0 < R) (hL : 0 ≤ L) (hy : y ∈ reserve R L)
    (hx : p.2.1 ≤ R + 2 * L) (hu : |p.2.2| < R)
    (hs : ∀ u ∈ Icc (-R) R, spacelike p (rim R i u)) : spacelike p y := by
  have hd := lateral hR hL hy hx
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  obtain ⟨ha,hb⟩ := abs_lt.mp hy.1
  obtain ⟨hc,he⟩ := abs_lt.mp hy.2.1
  unfold spacelike
  rcases le_total y.1 p.1 with h | h
  · have hw := hs R (right_mem_Icc.mpr (neg_le_self hR.le))
    have hz : orient i (width R R) = 0 := by cases i <;> simp [width]
    simp only [spacelike,rim,hz,sub_zero] at hw
    linarith only [hd, hw, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he.le),
      mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl.le),
      mul_nonneg hR.le (sub_nonneg.mpr ha.le)]
  have hw := hs (-R) (left_mem_Icc.mpr (neg_le_self hR.le))
  have hz : orient i (width R (-R)) = 0 := by cases i <;> simp [width]
  simp only [spacelike,rim,hz,sub_zero] at hw
  linarith only [hd, hw, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc.le),
    mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hr.le),
    mul_nonneg hR.le (sub_nonneg.mpr hb.le)]

private theorem width_bound (hR : 0 < R) (u : ℝ) : width R u ≤ R := by
  exact (Real.sqrt_le_iff.mpr ⟨hR.le,sub_le_self _ (sq_nonneg _)⟩)

theorem reserve_disk (hR : 0 < R) (hL : 0 ≤ L)
    (hp : p ∈ disk R) (hy : y ∈ reserve R L) : spacelike p y := by
  obtain ⟨hu,hx,hs⟩ := mem_disk_iff.mp hp
  exact reserve_separate hR hL hy
    (by linarith only [hx, width_bound hR p.2.2, le_abs_self p.2.1, hL]) hu (hs true)

theorem reserve_arm (hR : 0 < R) (hL : 0 ≤ L) (hk : |k| * R < 1)
    (hp : p ∈ constantArm R L k i) (hy : y ∈ reserve R L) : spacelike p y := by
  obtain ⟨⟨hu,ho,hs⟩,hx,_⟩ := (show p ∈ rawArm R L i (fun a => k*a) (fun a => k*a^2)
    from interior_subset hp)
  refine reserve_separate hR hL hy ?_ hu hs
  have ht : k * p.2.2 ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)).trans hk.le)
  have hh : p.2.1 ≤ orient i p.2.1 := by
    cases i
    · have hw : 0 ≤ width R p.2.2 := Real.sqrt_nonneg _
      rw [orient_false] at ho ⊢
      linarith only [hw,ho]
    exact le_rfl
  linarith only [hh, hx, width_bound hR p.2.2,mul_le_mul_of_nonneg_right ht hL]

end UniqueCFT.Geometry.Sector
end
