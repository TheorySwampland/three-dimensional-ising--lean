module

public import UniqueCFT.Entropy.Isolated.Window
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exhausting the upper half-plane by off-centre capped strips

A first horizontal enlargement leaves the radius fixed. At subsequent
steps the period doubles while the radius quadruples. The left margin
is a quarter of the total reserved width. The previous shallow region
then stays outside the next cap.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Filter Set

variable {L m e R : ℝ}

/-- The test is stationary. Only the origin of the period changes. -/
def origin (m : ℝ) (n : ℕ) := m - 2^n*m

def broadCap (R L m : ℝ) (n : ℕ) :=
  atX (origin m n) (capWindow (2*(4^n*R)) (2*2^n*L))

def broadPrior (m e : ℝ) (n : ℕ) :=
  atX (origin m n) (prior (3*(2^n*m)) e)

def broadSlice (L m e : ℝ) (n : ℕ) :=
  atX (origin m n) (slice (2*2^n*L) (2^n*m) (3*(2^n*m)) e)

@[simp] theorem origin_zero (m : ℝ) : origin m 0 = 0 := by simp [origin]

@[simp] theorem broadCap_zero (R L m : ℝ) :
    broadCap R L m 0 = capWindow (2*R) (2*L) := by simp [broadCap]

theorem broadCap_open (R L m : ℝ) (n : ℕ) : IsOpen (broadCap R L m n) :=
  atX_open _ (open_capWindow _ _)

theorem broadCap_above (R L m : ℝ) (n : ℕ) : broadCap R L m n ⊆ above 0 :=
  cap_above _ _ _

theorem radius_ge (hR : 0 < R) (n : ℕ) : R ≤ 4^n*R :=
  le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))

theorem margin_lt (h : 2*R*e < m^2) (n : ℕ) :
    2*(4^n*R)*e < (2^n*m)^2 := by
  calc
    _ = 4^n * (2*R*e) := by ring
    _ < 4^n * m^2 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm n, pow_mul]; norm_num

theorem reserve_lt (hL : 2*m < L) (n : ℕ) : 2^n*m + 3*(2^n*m) < 2*2^n*L := by
  linarith only [mul_lt_mul_of_pos_left hL (by positivity : (0:ℝ) < 2^n)]

theorem broadSlice_contains (hL : 2*m < L) (n : ℕ) :
    shallowWindow L m e ⊆ broadSlice L m e n := by
  have hv := le_mul_of_one_le_left (sub_pos.mpr hL).le
    (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))
  rintro z ⟨hx,hy,hu,hv'⟩
  apply atX_slice.mpr
  unfold origin
  exact ⟨by linarith only [hx],by linarith only [hL,hy,hv],hu,hv'⟩

theorem broadCap_initial (hL : 0 < L) :
    capWindow (2*R) L ⊆ broadCap R L m 0 := by
  rw [broadCap_zero]
  rintro z ⟨hu,hv,hx,hy⟩
  exact ⟨hu,hv,hx,by linarith only [hy,hL]⟩

theorem broadPrior_initial (hm : 0 < m) (hR : 0 < R) (h : 2*R*e < m^2) :
    Disjoint (prior m e) (broadCap R L m 0) := by
  simpa only [broadCap_zero,atX_zero] using
    prior_disjoint (x := 0) (y := 0) (d := m) (L := 2*L) hm hR h le_rfl

theorem broadPrior_disjoint (hm : 0 < m) (hR : 0 < R) (h : 2*R*e < m^2) (n : ℕ) :
    Disjoint (broadPrior m e n) (broadCap R L m (n+1)) := by
  apply prior_disjoint (by positivity) (by positivity) (margin_lt h (n+1))
  rw [origin,origin,pow_succ]
  exact le_of_eq (by ring)

theorem broadCap_increasing (hm : 0 < m) (hL : 2*m < L) (hR : 0 < R) :
    Monotone (broadCap R L m) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  obtain ⟨ha,hb,hc,hd⟩ := atX_cap.mp hz
  have hr : 2*(4^n*R) ≤ 2*(4^(n+1)*R) := by
    rw [pow_succ]
    linarith only [show 0 < 4^n*R by positivity]
  have hw : capWidth (2*(4^n*R)) z.im ≤ capWidth (2*(4^(n+1)*R)) z.im :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) ha.le)
  refine atX_cap.mpr ⟨ha,hb.trans_le hr,?_,?_⟩
  · unfold origin at hc ⊢
    rw [pow_succ (2:ℝ)]
    linarith only [hc,hw,show 0 < 2^n*m by positivity]
  · unfold origin at hd ⊢
    rw [pow_succ (2:ℝ)]
    linarith only [hd,hw,mul_lt_mul_of_pos_left hL (by positivity : (0:ℝ) < 2^n),
      show 0 < 2^n*m by positivity]

theorem broadCap_cover (hm : 0 < m) (hL : 2*m < L) (hR : 0 < R) :
    (⋃ n, broadCap R L m n) = above 0 := by
  refine Subset.antisymm (iUnion_subset (broadCap_above R L m)) ?_
  intro z hz
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hm
  have hr := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const hR
  obtain ⟨n,hx,hx',hy⟩ := ((hl.eventually (eventually_gt_atTop (m-z.re))).and
    ((hl.eventually (eventually_gt_atTop (z.re-m))).and
      (hr.eventually (eventually_gt_atTop z.im)))).exists
  change 0 < z.im at hz
  change m-z.re < 2^n*m at hx
  change z.re-m < 2^n*m at hx'
  change z.im < 4^n*R at hy
  have hw : 0 ≤ capWidth (2*(4^n*R)) z.im := Real.sqrt_nonneg _
  refine mem_iUnion.mpr ⟨n,atX_cap.mpr ⟨hz,by linarith only [hz,hy],?_,?_⟩⟩
  · unfold origin
    linarith only [hw,hx]
  · unfold origin
    linarith only [hw,hx',mul_lt_mul_of_pos_left hL (by positivity : (0:ℝ) < 2^n),
      show 0 < 2^n*m by positivity]

end UniqueCFT.Entropy.Isolated
end
