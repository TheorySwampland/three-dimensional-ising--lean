module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar identities for a spectral interpolation between two entropies.
An entry with zero spectral weight contributes identically zero, even if
its logarithm would be singular at an endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.SSA

open Set

def blend (q s t : ℝ) := (1 - t) * q + t * s

/-- Optimal value of the scalar quadratic test. -/
def peak (q s u t : ℝ) := (q * u) ^ 2 / blend q s t

variable {q s t : ℝ}

theorem blend_pos (hq : 0 < q) (hs : 0 ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < blend q s t :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hq) (mul_nonneg ht.1.le hs)

theorem test_le_peak (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) (u y : ℝ) :
    2 * q * u * y - blend q s t * y ^ 2 ≤ peak q s u t := by
  rcases hq.eq_or_lt with hq | hq
  · rw [← hq]
    simpa [peak, blend] using mul_nonneg (mul_nonneg ht.1.le hs) (sq_nonneg y)
  rw [peak, le_div_iff₀ (blend_pos hq hs ht)]
  nlinarith only [sq_nonneg (blend q s t * y - q * u)]

theorem test_eq_peak (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    2 * q * u * (q * u / blend q s t) - blend q s t * (q * u / blend q s t) ^ 2 =
      peak q s u t := by
  rcases hq.eq_or_lt with hq | hq
  · simp [← hq, peak]
  have hd := (blend_pos hq hs ht).ne'
  unfold peak
  field_simp
  ring

theorem log_term_continuous (hq : 0 ≤ q) (u : ℝ) (hw : q * u ^ 2 ≤ s) :
    ContinuousOn (fun t => q * u ^ 2 * Real.log (blend q s t)) (Icc 0 1) := by
  by_cases hz : q * u ^ 2 = 0
  · simp only [hz, zero_mul]
    exact continuousOn_const
  have hq' : 0 < q := hq.lt_of_ne fun h => hz (by rw [← h, zero_mul])
  have hs := lt_of_lt_of_le ((mul_nonneg hq (sq_nonneg u)).lt_of_ne (Ne.symm hz)) hw
  have hc : ContinuousOn (blend q s) (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul_const q).add (continuousOn_id.mul_const s)
  refine (hc.log ?_).const_mul _
  intro t ht
  rcases ht.2.eq_or_lt with h | h
  · simp [h, blend, hs.ne']
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hq') (mul_nonneg ht.1 hs.le)).ne'

theorem log_term_derivative (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    HasDerivAt (fun x => q * u ^ 2 * Real.log (blend q s x))
      ((q * u ^ 2 - peak q s u t) / t) t := by
  rcases hq.eq_or_lt with hq | hq
  · simpa [← hq, peak] using hasDerivAt_const t (0 : ℝ)
  have hd := (blend_pos hq hs ht).ne'
  have hb : HasDerivAt (blend q s) (-1 * q + 1 * s) t :=
    (((hasDerivAt_id' t).const_sub 1).mul_const q).add ((hasDerivAt_id' t).mul_const s)
  refine ((hb.log hd).const_mul _).congr_deriv ?_
  have ht' := ht.1.ne'
  unfold peak
  field_simp
  unfold blend
  ring

end UniqueCFT.Entropy.SSA
end
