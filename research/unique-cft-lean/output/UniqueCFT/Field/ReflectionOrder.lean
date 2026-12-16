module

public import UniqueCFT.Field.ReflectionConvex
import Mathlib.Tactic.Linarith

/-! The radial reflection inequality alone controls the order of the
kernel. Axial tests give convexity and transverse tests give monotonicity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

variable {F : ℝ → ℝ}

/-- Constraining the insertions to the time axis gives a positive Hankel kernel. -/
theorem RadialRP.hankel (hf : RadialRP F) : HankelPositive F := by
  intro n t c ht
  have h (i j : Fin n) : Real.sqrt ((t i + t j) ^ 2) = t i + t j :=
    Real.sqrt_sq (add_pos (ht i) (ht j)).le
  simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, h] using
    hf n t (fun _ => 0) c ht

/-- Equal-time insertions separated in a transverse direction give
monotonicity without clustering or any lattice estimate. -/
theorem RadialRP.antitone (hf : RadialRP F) : AntitoneOn F (Set.Ioi 0) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  let d := Real.sqrt (t ^ 2 - s ^ 2)
  have hd : ‖(d : ℂ)‖ ^ 2 = t ^ 2 - s ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hst _))
  have hr : Real.sqrt (s ^ 2 + ‖(d : ℂ)‖ ^ 2) = t := by
    rw [hd, add_sub_cancel, Real.sqrt_sq ht.le]
  have h := hf 2 (fun _ => s / 2) ![0, (d : ℂ)] ![1, -1] (fun _ => half_pos hs)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_halves,
    sub_self, sub_zero, zero_sub, norm_neg, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, Real.sqrt_sq hs.le, hr] at h
  linarith

/-- A continuous radial reflection-positive kernel is convex away from zero. -/
theorem RadialRP.convex (hf : RadialRP F) (hc : ContinuousOn F (Set.Ioi 0)) :
    ConvexOn ℝ (Set.Ioi 0) F :=
  hf.hankel.convex hc

end UniqueCFT
end
