module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Short windows inside an interval of net descent.
A lower bound on one-step increments controls the oscillations just after
a maximum and just before a later minimum. No upper slope bound is required. -/

@[expose] public section
namespace UniqueCFT.Selection

/-- The potential loses at most `e` in any one step after time `T`. -/
def LowerSlope (M : ℕ → ℝ) (T : ℕ) (e : ℝ) : Prop :=
  ∀ n, T ≤ n → M n ≤ M (n + 1) + e

/-- The centered discrete window of radius `L` has oscillation from its
center at most `E`. Addition avoids truncated subtraction at the origin. -/
def Quiet (M : ℕ → ℝ) (p L : ℕ) (E : ℝ) : Prop :=
  ∀ n, p ≤ n + L → n ≤ p + L → |M n - M p| ≤ E

variable {M : ℕ → ℝ} {a b T L : ℕ} {e δ : ℝ}

/-- Sum the lower increment bound on an arbitrary finite interval. -/
theorem LowerSlope.accumulate (h : LowerSlope M T e) (ha : T ≤ a) (hab : a ≤ b) :
    M a ≤ M b + ((b - a : ℕ) : ℝ) * e := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Nat.succ_sub hab, Nat.cast_succ, add_mul, one_mul]
    linarith only [ih, h b (ha.trans hab)]

/-- An interval of at most `d` steps loses at most `d * e`. -/
theorem LowerSlope.bound (h : LowerSlope M T e) (he : 0 ≤ e)
    (ha : T ≤ a) (hab : a ≤ b) {d : ℕ} (hd : b ≤ a + d) :
    M a ≤ M b + (d : ℝ) * e := by
  have hd' : b - a ≤ d := by omega
  exact (h.accumulate ha hab).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd') he) _)

/-- From a large drop over an interval, extract two quiet windows with a
fixed drop still visible at their centers. The margins allow subsequent
replacement of a center by a point up to one radius away. -/
theorem exists_quiet_pair (h : LowerSlope M T e) (he : 0 ≤ e) (ha : T ≤ a)
    (hab : a ≤ b) (hdrop : δ / 2 ≤ M a - M b)
    (hL : 0 < L) (hsmall : 32 * (L : ℝ) * e < δ) :
    ∃ p q : ℕ, a + 2 * L ≤ p ∧ p + 2 * L < q ∧ q + 2 * L < b ∧
      Quiet M p (2 * L) (6 * (L : ℝ) * e) ∧
      Quiet M q (2 * L) (6 * (L : ℝ) * e) ∧ δ / 4 ≤ M p - M q := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) M
    (Finset.nonempty_Icc.mpr hab)
  obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (Finset.Icc x b) M
    (Finset.nonempty_Icc.mpr hxb)
  obtain ⟨hxy, hyb⟩ := Finset.mem_Icc.mp hy
  have hbig : δ / 2 ≤ M x - M y :=
    hdrop.trans (sub_le_sub (hmax a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
      (hmin b (Finset.mem_Icc.mpr ⟨hxb, le_rfl⟩)))
  have htx := ha.trans hax
  have hlong : x + 16 * L < y := by
    by_contra! hshort
    have hle := h.bound he htx hxy hshort
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith only [hle, hbig, hsmall]
  have hleft (n : ℕ) (hl : x ≤ n) (hr : n ≤ x + 6 * L) :
      M x ≤ M n + 6 * (L : ℝ) * e ∧ M n ≤ M x := by
    refine ⟨?_, hmax n (Finset.mem_Icc.mpr ⟨hax.trans hl, by omega⟩)⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.bound he htx hl hr
  have hright (n : ℕ) (hl : y ≤ n + 6 * L) (hr : n ≤ y) :
      M n ≤ M y + 6 * (L : ℝ) * e ∧ M y ≤ M n := by
    have hxn : x ≤ n := by omega
    refine ⟨?_, hmin n (Finset.mem_Icc.mpr ⟨hxn, hr.trans hyb⟩)⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.bound he (htx.trans hxn) hr hl
  let p := x + 4 * L
  let q := y - 4 * L
  obtain ⟨hp, hp'⟩ := hleft p (by omega) (by omega)
  obtain ⟨hq, hq'⟩ := hright q (by omega) (by omega)
  refine ⟨p, q, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨h₁, h₂⟩ := hleft n (by omega) (by omega)
    exact abs_le.mpr ⟨by linarith only [hp', h₁], by linarith only [hp, h₂]⟩
  · intro n hn hn'
    obtain ⟨h₁, h₂⟩ := hright n (by omega) (by omega)
    exact abs_le.mpr ⟨by linarith only [hq, h₂], by linarith only [hq', h₁]⟩
  · have hp₀ := h.bound he htx (b := p) (by omega) (d := 4 * L) le_rfl
    have hq₀ := h.bound he (a := q) (b := y) (by omega) (by omega) (d := 4 * L) (by omega)
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hp₀ hq₀
    linarith only [hp₀, hq₀, hbig, hsmall]

end UniqueCFT.Selection
