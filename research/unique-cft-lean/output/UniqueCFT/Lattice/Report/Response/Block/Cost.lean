module

public import UniqueCFT.Lattice.Report.Response.Block.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale-independent covariance bound suitable for summation.
The squared half-distance cancels the quadratic growth of the shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {L : Functional} {b s n : ℕ} {z : Site} {F : SpinConfiguration → ℝ}
    {C ζ K M θ : ℝ}

theorem pair_cost (h : Principal ν L b C ζ) (hb : 2 ≤ b) (hc : 0 < C)
    (hζ : 0 < ζ) (hθ : θ ≤ ζ) (hK : 0 < K) (hax : Axial ν K)
    (hs : 0 < s) (hn : 0 < n) (hz : halfRadius z ≤ n)
    (hf : SpinLocal (box s) F) (hF : L F = 0)
    (hM : 0 < M) (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    |spinCov ν F (shiftReading (s • z) F)| * axialCorrelation ν s * ((halfRadius z : ℝ)+1)^2 ≤
      (pairConstant K C b * M^2 * n^2 * axialCorrelation ν (s*n)) * charge b n θ (halfRadius z) := by
  let m := halfRadius z
  have hu := axial_pos ν s
  have hv := axial_pos ν (s*n)
  have hw := charge_nonneg b n θ m
  have hm : 2*m ≤ latticeRadius z := by unfold m halfRadius; omega
  by_cases ht : m < b
  · have h₁ := hax s 1 n hs zero_lt_one hn
    rw [mul_one,Nat.cast_one,one_pow,one_mul] at h₁
    have h₂ : ((m:ℝ)+1)^2 ≤ (b:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt ht) 2
    have h₃ : K * (b:ℝ)^2 ≤ pairConstant K C b :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK.le
    calc
      _ ≤ M^2 * (K * ((n:ℝ)^2 * axialCorrelation ν (s*n))) * (b:ℝ)^2 :=
        mul_le_mul (mul_le_mul (near_pair hf hM he _) h₁ hu.le (sq_nonneg _))
          h₂ (sq_nonneg _) (by positivity)
      _ = (K * (b:ℝ)^2) * (M^2 * n^2 * axialCorrelation ν (s*n)) := by ring
      _ ≤ pairConstant K C b * (M^2 * n^2 * axialCorrelation ν (s*n)) :=
        mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc]
        exact le_mul_of_one_le_right (by have := pairConstant_pos hK hc b; positivity)
          (charge_short ht)
  have hm' : 0 < m := by omega
  have hm₁ : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm'
  have h₁ : axialCorrelation ν (s*m) * ((m:ℝ)+1)^2 ≤
      4 * (K * ((n:ℝ)^2 * axialCorrelation ν (s*n))) := by
    have h₂ : ((m:ℝ)+1)^2 ≤ (2*(m:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hm₁]) 2
    apply (mul_le_mul_of_nonneg_left h₂ (axial_pos ν (s*m)).le).trans
    exact (show _ = 4 * ((m:ℝ)^2 * axialCorrelation ν (s*m)) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hax s m n hs hm' hz) (by norm_num))
  have h₂ := charge_gain (b := b) hn hm' hζ hθ
  have h₃ : K * (4*C^2) ≤ pairConstant K C b :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hK.le
  apply (mul_le_mul_of_nonneg_right (far_pair h hb hc hs (le_of_not_gt ht) hm hf hF hM he)
    (sq_nonneg _)).trans
  calc
    _ = C^2 * M^2 * ((1/(m : ℝ))^ζ)^2 * (axialCorrelation ν (s*m) * ((m:ℝ)+1)^2) := by ring
    _ ≤ C^2 * M^2 * charge b n θ m * (4 * (K * ((n:ℝ)^2 * axialCorrelation ν (s*n)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₁
        (mul_nonneg (axial_pos ν _).le (sq_nonneg _)) (by positivity)
    _ = (K * (4*C^2)) * (M^2 * n^2 * axialCorrelation ν (s*n) * charge b n θ m) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₃ (by positivity :
      0 ≤ M^2 * n^2 * axialCorrelation ν (s*n) * charge b n θ m)).trans_eq (by unfold m; ring)

end UniqueCFT.Report.Response.Block
end
