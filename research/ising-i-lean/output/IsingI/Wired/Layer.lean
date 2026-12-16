module

public import IsingI.Wired.Basic
import IsingI.SquareBubble

/-! Summing magnetization layer widths through a given dyadic scale. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Record

/-- Cauchy–Schwarz in the cube bounds the susceptibility mass by the
square bubble, so a single layer can absorb the cost of rounding. -/
theorem radius_le_wiredCost_mul (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    (r : ℝ) ≤ 27 * wiredCost ν r := by
  have hs := squareBubble_lower ν hr
  rw [mul_div_assoc] at hs
  have hm : 1 / 27 ≤ bubble ν r / mass ν r := (le_div_iff₀ (mass_pos ν hr)).mpr hs
  unfold wiredCost
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) r)]

theorem one_le_wiredCost_mul (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    1 ≤ 27 * wiredCost ν r :=
  (show (1 : ℝ) ≤ r by exact_mod_cast hr).trans (radius_le_wiredCost_mul ν hr)

theorem wiredCost_pos (ν : CriticalState) {r : ℕ} (hr : 0 < r) : 0 < wiredCost ν r := by
  linarith only [one_le_wiredCost_mul ν hr]

theorem wiredTime_succ (ν : CriticalState) (m : ℕ) :
    wiredTime ν (m+1) = wiredTime ν m + wiredCost ν (2^(m+1)) :=
  Finset.sum_range_succ _ _

/-- The first layer absorbs any finite starting depth. Each later
integer rounding costs at most 27 times the width for that scale. -/
theorem exists_wiredTime_depth_bound (ν : CriticalState) (d : ℕ → ℕ) {K : ℝ}
    (hK : 0 < K)
    (hstep : ∀ m : ℕ, (d (m+1) : ℝ) ≤ d m + 1 + K * wiredCost ν (2^(m+1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (d m : ℝ) ≤ C * wiredTime ν m := by
  let C := 27 * (d 0 : ℝ) + 27 + K
  have hd : 0 ≤ (d 0 : ℝ) := Nat.cast_nonneg _
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro m
  induction m with
  | zero =>
    simp only [wiredTime, Nat.zero_add, Finset.sum_range_one, pow_zero]
    calc
      _ ≤ (d 0 : ℝ) * (27 * wiredCost ν 1) :=
        le_mul_of_one_le_right hd (one_le_wiredCost_mul ν (by decide))
      _ = (27 * (d 0 : ℝ)) * wiredCost ν 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (wiredCost_pos ν (by decide)).le
  | succ m ih =>
    rw [wiredTime_succ, mul_add]
    have hs : 27 + K ≤ C := by unfold C; linarith
    have hw := one_le_wiredCost_mul ν (show 0 < 2^(m+1) by positivity)
    have hc := mul_le_mul_of_nonneg_right hs (wiredCost_pos ν (show 0 < 2^(m+1) by positivity)).le
    linarith only [hstep m, ih, hw, hc]

/-- Summing the successive depth bounds gives the arm estimate at the
ceiling of a fixed multiple of the dyadic sum. -/
theorem WiredLayerBound.timeBound {ν : CriticalState} (h : WiredLayerBound ν) :
    WiredTimeBound ν := by
  obtain ⟨d, K, hK, hlevel, hstep⟩ := h
  obtain ⟨C, hC, hdepth⟩ := exists_wiredTime_depth_bound ν d hK hstep
  refine ⟨C, hC, fun m => ?_⟩
  have hd : d m ≤ ⌈C * wiredTime ν m⌉₊ :=
    Nat.cast_le.mp ((hdepth m).trans (Nat.le_ceil _))
  exact (wiredArm_antitone hd).trans (hlevel m)

end IsingI
end
