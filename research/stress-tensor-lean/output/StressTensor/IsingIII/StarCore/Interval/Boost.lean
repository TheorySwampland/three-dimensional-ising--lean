module

public import StressTensor.IsingIII.StarCore.Interval.Basic

/-! Axis boosts preserve the future time orientation as well as the
Minkowski square. They therefore transport both tips of an interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski
open Matrix

namespace Interval

theorem spatial_lt {x : Point 2} (hx : x ∈ openFutureCone 2) (j : Fin 2) :
    |x j.succ| < x 0 := by
  refine lt_of_le_of_lt (Real.le_sqrt_of_sq_le ?_) ((future_iff x).mp hx)
  rw [sq_abs]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem square_lorentz {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsProperOrthochronous L)
    (x : Point 2) : square (L *ᵥ x) = square x := by
  calc
    square (L *ᵥ x) = x ⬝ᵥ (Lᵀ *ᵥ (metric ℝ 2 *ᵥ (L *ᵥ x))) := by
      rw [dotProduct_mulVec x, vecMul_transpose]
      rfl
    _ = square x := by
      rw [mulVec_mulVec, mulVec_mulVec, hL.1.1]
      rfl

theorem boost_time (j : Fin 2) (s : ℝ) (x : Point 2) :
    Diamond.boostEquiv j s x 0 = Real.cosh s * x 0 + Real.sinh s * x j.succ := by
  change (Diamond.boostMatrix j s *ᵥ x) 0 = _
  fin_cases j <;> simp [Diamond.boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

theorem boost_space (j : Fin 2) (s : ℝ) (x : Point 2) :
    Diamond.boostEquiv j s x j.succ = Real.sinh s * x 0 + Real.cosh s * x j.succ := by
  change (Diamond.boostMatrix j s *ᵥ x) j.succ = _
  fin_cases j <;> simp [Diamond.boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

theorem boost_future (j : Fin 2) (s : ℝ) {x : Point 2} (hx : x ∈ openFutureCone 2) :
    Diamond.boostEquiv j s x ∈ openFutureCone 2 := by
  refine ⟨?_, (square_lorentz (Diamond.boostMatrix_proper j s) x).trans_lt hx.2⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (spatial_lt hx j)
  rw [boost_time, Real.cosh_eq, Real.sinh_eq]
  have hp := mul_pos (Real.exp_pos s) (show 0 < x 0 + x j.succ by linarith)
  have hn := mul_pos (Real.exp_pos (-s)) (sub_pos.mpr h₂)
  linarith only [hp, hn]

theorem boost (j : Fin 2) (s : ℝ) (p q : Point 2) :
    Diamond.boostEquiv j s '' interval p q =
      interval (Diamond.boostEquiv j s p) (Diamond.boostEquiv j s q) := by
  refine image _ (Diamond.boostEquiv j s).surjective ?_ p q
  intro x y
  rw [← map_sub]
  refine ⟨fun h => ?_, boost_future j s⟩
  have hi : (Diamond.boostEquiv j s).symm (Diamond.boostEquiv j s (x - y)) ∈
      openFutureCone 2 := boost_future j (-s) h
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hi

end Interval

theorem ConeImage.boost_interval {p q : Point 2} (h : ConeImage (interval p q))
    (j : Fin 2) (s : ℝ) :
    ConeImage (interval (Diamond.boostEquiv j s p) (Diamond.boostEquiv j s q)) := by
  rw [← Interval.boost]
  exact h.lorentz _ (Diamond.boostMatrix_proper j s)

end StressTensor.IsingIII.StarCore
end
