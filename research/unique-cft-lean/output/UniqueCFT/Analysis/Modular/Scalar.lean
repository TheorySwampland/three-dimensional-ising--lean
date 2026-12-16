module

public import UniqueCFT.Analysis.Modular.Contour.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-! Scalar coordinates for modular smoothing on the compact transform
interval. The square-root factor sets both endpoint values to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

abbrev Axis := Set.Icc (0 : ℝ) 1

/-- Logarithm of the modular operator in the C coordinate. -/
def logRatio (s : ℝ) := Real.log ((1 - s) / s)

/-- The scalar multiplier on the vacuum side of the smoothing. -/
def wave (z : ℂ) (s : ℝ) : ℂ :=
  (Real.sqrt (s * (1 - s)) : ℂ) * Contour.phi z (-(logRatio s : ℂ))

@[simp] theorem wave_zero (z : ℂ) : wave z 0 = 0 := by simp [wave]

@[simp] theorem wave_one (z : ℂ) : wave z 1 = 0 := by simp [wave]

theorem wave_ne_zero (z : ℂ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) : wave z s ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hs
    (sub_pos.mpr hs'))).ne') (Complex.exp_ne_zero _)

end UniqueCFT.Modular
end
