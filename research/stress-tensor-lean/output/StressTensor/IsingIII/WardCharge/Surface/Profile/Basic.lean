module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! A smooth decreasing transition across the spherical layer of half-width ε. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter Set
open scoped Topology ContDiff

def profile (s : ℝ) : ℝ := Real.smoothTransition ((1 - s) / 2)

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)

theorem profile_left {s : ℝ} (h : s ≤ -1) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (show 1 ≤ (1 - s) / 2 by linarith)

theorem profile_right {s : ℝ} (h : 1 ≤ s) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (show (1 - s) / 2 ≤ 0 by linarith)

theorem profile_antitone : Antitone profile :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h 1) zero_le_two)

def edge (r ε t : ℝ) : ℝ := profile ((t - r) / ε)

theorem edge_smooth (r ε : ℝ) : ContDiff ℝ ∞ (edge r ε) :=
  profile_smooth.comp ((contDiff_id.sub (contDiff_const (c := r))).div_const ε)

variable {r ε t : ℝ}

theorem edge_left (hε : 0 < ε) (h : t ≤ r - ε) : edge r ε t = 1 :=
  profile_left ((div_le_iff₀ hε).mpr (by linarith))

theorem edge_right (hε : 0 < ε) (h : r + ε ≤ t) : edge r ε t = 0 :=
  profile_right ((le_div_iff₀ hε).mpr (by linarith))

theorem edge_antitone (r : ℝ) (hε : 0 < ε) : Antitone (edge r ε) :=
  fun _ _ h => profile_antitone (div_le_div_of_nonneg_right (sub_le_sub h (le_refl r)) hε.le)

theorem edge_deriv_nonpos (r : ℝ) (hε : 0 < ε) (t : ℝ) : deriv (edge r ε) t ≤ 0 :=
  (edge_antitone r hε).deriv_nonpos

theorem edge_deriv_zero (hε : 0 < ε) (h : t ∉ Icc (r - ε) (r + ε)) :
    deriv (edge r ε) t = 0 := by
  rcases not_and_or.mp (mt mem_Icc.mpr h) with hlt | hgt
  · have he : edge r ε =ᶠ[𝓝 t] fun _ => 1 :=
      (gt_mem_nhds (lt_of_not_ge hlt) : ∀ᶠ s in 𝓝 t, s < r - ε).mono
        fun _ hs => edge_left hε hs.le
    rw [he.deriv_eq, deriv_const']
  · have he : edge r ε =ᶠ[𝓝 t] fun _ => 0 :=
      (lt_mem_nhds (lt_of_not_ge hgt) : ∀ᶠ s in 𝓝 t, r + ε < s).mono
        fun _ hs => edge_right hε hs.le
    rw [he.deriv_eq, deriv_const']

end StressTensor.IsingIII.WardCharge.Surface
end
