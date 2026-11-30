module

public import NonzeroQFT.SpectralYukawa
import NonzeroQFT.SpectralYukawaFourier

/-! The delayed Yukawa kernel is the inverse Fourier integral of the mass-shell weight. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open MeasureTheory

/-- Exchanging the positive mass and delay in the forward transform gives the inverse
transverse representation used in (A15). -/
theorem yukawaSlice_eq_integral_yukawaShellWeight {m t : ℝ}
    (hm : 0 < m) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 2)) :
    (yukawaSlice m t y : ℂ) =
      ∫ k, Complex.exp (Complex.I * (inner ℝ k y : ℂ)) * (yukawaShellWeight m t k : ℂ) := by
  have hFourier := integral_yukawaSlice_fourier ht m (-y)
  rw [abs_of_pos hm, norm_neg] at hFourier
  calc
    (yukawaSlice m t y : ℂ) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (∫ k, Complex.exp (((-inner ℝ (-y) k : ℝ) : ℂ) * Complex.I) *
            (yukawaSlice t m k : ℂ)) := by
      rw [hFourier, ← Complex.ofReal_mul]
      congr 1
      unfold yukawaSlice
      ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with k
      rw [yukawaShellWeight_eq_slice, Complex.ofReal_mul, inner_neg_left, neg_neg,
        real_inner_comm y k, mul_comm ((inner ℝ y k : ℝ) : ℂ) Complex.I]
      ring

end NonzeroQFT
