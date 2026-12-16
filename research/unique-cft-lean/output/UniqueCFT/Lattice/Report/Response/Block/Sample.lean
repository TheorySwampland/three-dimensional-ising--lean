module

public import UniqueCFT.Lattice.Report.Response.Block.Row
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite weighted sum of translated zero-response readings after
rescaling to the coarse magnetic unit. Uniformity in the fine width
allows successive applications at unboundedly many scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {L : Functional} {s n : ℕ} {S : Finset Site}
    {w : Site → ℝ} {F : SpinConfiguration → ℝ} {M B : ℝ}

/-- Convert the unnormalized sum of fine readings to the coarse unit. -/
def coarseFactor (ν : CriticalState) (s n : ℕ) :=
  arm ν s / ((n : ℝ)^3 * arm ν (s*n))

theorem coarseFactor_pos (ν : CriticalState) (s : ℕ) (hn : 0 < n) :
    0 < coarseFactor ν s n := div_pos (arm_pos ν s) (mul_pos (by positivity) (arm_pos ν _))

theorem coarseFactor_sq (ν : CriticalState) (s n : ℕ) :
    coarseFactor ν s n ^ 2 = axialCorrelation ν s / ((n:ℝ)^6 * axialCorrelation ν (s*n)) := by
  rw [coarseFactor,div_pow,mul_pow,arm_sq,arm_sq,← pow_mul]

theorem card_bound (hn : 0 < n) (hS : S ⊆ box n) : (S.card : ℝ) ≤ 27 * (n:ℝ)^3 := by
  have hh : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  apply (Nat.cast_le.mpr (Finset.card_le_card hS)).trans
  rw [box_card_cast]
  exact (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+1 ≤ 3*n by linarith) 3).trans_eq (by ring)

namespace Parameter

variable (P : Parameter ν L)

theorem sample_raw (hs : 0 < s) (hn : 0 < n) (hS : S ⊆ box n)
    (hw : ∀ i ∈ S, |w i| ≤ B) (hB : 0 ≤ B)
    (hf : SpinLocal (box s) F) (hF : L F = 0)
    (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, sample s S w F σ ^ 2 ∂ν.val.toMeasure) * axialCorrelation ν s ≤
      27 * P.rowConstant * B^2 * M^2 * (n:ℝ)^6 * axialCorrelation ν (s*n) *
        (n:ℝ)^(-P.exponent) := by
  let q := P.rowConstant * M^2 * (n : ℝ)^3 * axialCorrelation ν (s*n) * (n:ℝ)^(-P.exponent)
  have hq : 0 ≤ q := by
    have := P.rowConstant_pos
    have := axial_pos ν (s*n)
    unfold q
    positivity
  have hu := axial_pos ν s
  rw [sample_second s S w hf hc,Finset.sum_mul]
  apply le_trans (b := ∑ _i ∈ S, B^2 * q)
  · refine Finset.sum_le_sum fun i hi => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.row hs hn (hS hi) hS hf hF hM he) (sq_nonneg B))
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hu.le
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hw i hi) (hw j hj) (abs_nonneg _) hB) (abs_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_bound hn hS) (mul_nonneg (sq_nonneg B) hq)).trans_eq
    (by unfold q; ring)

/-- The normalized mean square is bounded by a fixed inverse power of
the block ratio. All coefficients may have either sign. -/
theorem sample_bound (hs : 0 < s) (hn : 0 < n) (hS : S ⊆ box n)
    (hw : ∀ i ∈ S, |w i| ≤ B) (hB : 0 ≤ B)
    (hf : SpinLocal (box s) F) (hF : L F = 0)
    (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, (coarseFactor ν s n * sample s S w F σ)^2 ∂ν.val.toMeasure) ≤
      27 * P.rowConstant * B^2 * M^2 * (n:ℝ)^(-P.exponent) := by
  have hp := axial_pos ν (s*n)
  simp only [mul_pow, integral_const_mul, coarseFactor_sq]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity), mul_comm (axialCorrelation ν s)]
  exact (P.sample_raw hs hn hS hw hB hf hF hc hM he).trans_eq (by ring)

end Parameter

end UniqueCFT.Report.Response.Block
end
