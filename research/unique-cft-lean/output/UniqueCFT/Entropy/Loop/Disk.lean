module

public import UniqueCFT.Entropy.Loop.Time

/-! A disk exterior estimate and the strip ceiling supply the uniform
disk remainder needed for the logarithmic time integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Set MeasureTheory

variable {S : Finset Site → ℝ} {b C d : ℝ}

def diskUpper (b C d : ℝ) : ℝ := max (141 * C / 4) (π * (max 1 (4 * d)) ^ 2 * b)

namespace DiskExterior

/-- The short-radius estimate uses only the area of one disk. -/
theorem disk_upper (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hsup : BddAbove (stripRate S '' Ioi 0)) (t : ℝ) : diskLog S t ≤ diskUpper b C d := by
  unfold diskLog diskUpper
  rcases le_total (max 1 (4 * d)) (exp t) with ht | ht
  · exact le_max_of_le_left (hd.diskRemainder_le h he ht)
  · apply le_max_of_le_right
    unfold diskRemainder
    have hs : 0 ≤ stripCeiling S :=
      (stripRate_nonneg h.submod h.translate h.nonneg h.site zero_le_one).trans
        (le_csSup hsup (mem_image_of_mem _ (show 1 ∈ Ioi (0 : ℝ) from zero_lt_one)))
    have hv := diskCost_increment_bound h.site (le_refl (0 : ℝ)) (exp_pos t).le
    rw [zero_add, diskCost_zero h.empty, sub_zero] at hv
    have hb := (abs_nonneg _).trans (h.site 0 ∅)
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos t).le ht 2) pi_pos.le) hb
    linarith only [(le_abs_self _).trans hv, hu,
      mul_nonneg (mul_nonneg pi_pos.le hs) (exp_pos t).le]

end DiskExterior
end UniqueCFT.Entropy.Sweep
end
