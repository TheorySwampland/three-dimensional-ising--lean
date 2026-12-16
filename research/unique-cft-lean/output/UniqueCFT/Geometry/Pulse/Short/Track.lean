module

public import UniqueCFT.Geometry.Pulse.Short.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transverse coordinates and single-rail estimates. The linear
allowance in the Taylor bound permits an additional Lipschitz packet
with slope one. The endpoint clearance is in physical coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L ε m x y p q : ℝ} {i j : Rails a L}

def depth (L x : ℝ) : ℝ := min x (L-x)

theorem le_depth : y ≤ depth L x ↔ y ≤ x ∧ y ≤ L-x := le_min_iff

theorem depth_sub (L x y : ℝ) : depth L x - depth L y ≤ |x-y| := by
  unfold depth
  rw [sub_le_iff_le_add',← min_add_add_right]
  apply le_min_iff.mpr
  constructor
  · linarith only [min_le_left x (L-x), le_abs_self (x-y)]
  · linarith only [min_le_right x (L-x),neg_le_abs (x-y)]

theorem depth_lip (L x y : ℝ) : |depth L x - depth L y| ≤ |x-y| := by
  refine abs_le.mpr ⟨?_,depth_sub L x y⟩
  rw [abs_sub_comm x y]
  linarith only [depth_sub L y x]

structure Track (a L ε m : ℝ) (g : ℝ → ℝ) where
  coord : ℝ ≃o ℝ
  diameter : 0 < a
  fraction : 0 < ε
  slow : ε ≤ 1
  shoulder : 0 < m
  stationary : ∀ y, depth L y ≤ m → g y = 0
  start : coord 0 = 0
  finish : coord L = L
  bounds : ∀ {p q}, p ≤ q → ε*(q-p) ≤ coord q - coord p ∧ coord q - coord p ≤ 2*(q-p)
  tangent : ∀ x, ∃ B : ℝ, ∀ y, |g y - g x - 2*B*(y-x)| ≤ 2/(a*ε)*(y-x)^2 + |y-x|
  remote : ∀ x y, y ∉ Ioo 0 L → |g x| ≤ 2/(a*ε)*(y-x)^2 + |y-x|

/-- Separation expressed in the common path parameter. -/
structure Tracks (i : Rails a L) (ε m : ℝ) where
  top : Track a L ε m i.g
  bottom : Track a L ε m i.swap.g
  gap : ∀ p q, 7*a/8 + ε*(p-q)^2/a ≤
    i.k (bottom.coord q) - i.g (top.coord p) + (top.coord p - bottom.coord q)^2/a

def Track.copy {g h : ℝ → ℝ} (e : Track a L ε m g) (he : g = h) : Track a L ε m h where
  coord := e.coord
  diameter := e.diameter
  fraction := e.fraction
  slow := e.slow
  shoulder := e.shoulder
  stationary := by rw [← he]; exact e.stationary
  start := e.start
  finish := e.finish
  bounds := e.bounds
  tangent := by rw [← he]; exact e.tangent
  remote := by rw [← he]; exact e.remote

def Tracks.swap (t : Tracks i ε m) : Tracks i.swap ε m where
  top := t.bottom
  bottom := t.top.copy (by rw [Rails.swap_swap])
  gap p q := by
    have he := t.gap q p
    simp only [Rails.swap_k,Rails.swap_g,Layer.lower,sub_sub_sub_cancel_left]
    rw [sub_sq_comm p q]
    rw [sub_sq_comm (t.bottom.coord p)]
    exact he

namespace Track

variable {g : ℝ → ℝ} (e : Track a L ε m g)

theorem distance (p q : ℝ) :
    ε*|p-q| ≤ |e.coord p-e.coord q| ∧ |e.coord p-e.coord q| ≤ 2*|p-q| := by
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (e.coord.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact e.bounds h
  · rw [abs_sub_comm p,abs_sub_comm (e.coord p),
      abs_of_nonneg (sub_nonneg.mpr (e.coord.monotone h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact e.bounds h

theorem inverse (x y : ℝ) : |e.coord.symm x-e.coord.symm y| ≤ |x-y|/ε := by
  rw [le_div_iff₀' e.fraction]
  simpa only [e.coord.apply_symm_apply] using (e.distance (e.coord.symm x) (e.coord.symm y)).1

theorem depth_lower (h : 0 ≤ depth L p) : ε*depth L p ≤ depth L (e.coord p) := by
  obtain ⟨hx,hy⟩ := le_depth.mp h
  have h₀ := (e.bounds hx).1
  have h₁ := (e.bounds (sub_nonneg.mp hy)).1
  rw [e.start,sub_zero,sub_zero] at h₀
  rw [e.finish] at h₁
  exact le_depth.mpr ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) e.fraction.le).trans h₀,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) e.fraction.le).trans h₁⟩

theorem depth_upper (h : 0 ≤ depth L (e.coord p)) : depth L (e.coord p) ≤ 2*depth L p := by
  obtain ⟨hx,hy⟩ := le_depth.mp h
  have h₀ := (e.bounds (e.coord.le_iff_le.mp (e.start.trans_le hx))).2
  have h₁ := (e.bounds (e.coord.le_iff_le.mp ((sub_nonneg.mp hy).trans_eq e.finish.symm))).2
  rw [e.start,sub_zero,sub_zero] at h₀
  rw [e.finish] at h₁
  unfold depth
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact min_le_min h₀ h₁

include e in
theorem endpoint {x : ℝ} (hx : 0 ≤ depth L x) :
    |g x| ≤ 2/(a*ε)*(depth L x)^2 + depth L x := by
  obtain ⟨h₀,h₁⟩ := le_depth.mp hx
  unfold depth
  rcases le_total x (L-x) with h | h
  · rw [min_eq_left h]
    simpa only [zero_sub,neg_sq,abs_neg,abs_of_nonneg h₀] using e.remote x 0 (by simp)
  · rw [min_eq_right h]
    simpa only [abs_of_nonneg h₁] using e.remote x L (by simp)

end Track
end UniqueCFT.Geometry.Pulse.Short
end
