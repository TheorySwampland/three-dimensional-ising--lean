module

public import UniqueCFT.Lattice.Report.Response.Block.Mean
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract just the magnetic part of a local reading. This creates a
zero-coefficient residual with a uniform second-moment bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {L : Functional} {s : ℕ} {F : SpinConfiguration → ℝ}
    {M K A : ℝ}

def residual (L : Functional) (s : ℕ) (F : SpinConfiguration → ℝ) : SpinConfiguration → ℝ :=
  F - L F • cellMean s

theorem residual_apply (L : Functional) (s : ℕ) (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    residual L s F σ = F σ - L F * cellMean s σ := rfl

theorem residual_local (L : Functional) (hf : SpinLocal (box s) F) :
    SpinLocal (box s) (residual L s F) := by
  intro σ τ h
  rw [residual_apply,residual_apply,hf σ τ h,mean_local s σ τ h]

theorem residual_centered (L : Functional) (hf : SpinLocal (box s) F)
    (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) :
    (∫ σ, residual L s F σ ∂ν.val.toMeasure) = 0 := by
  simp_rw [residual_apply]
  rw [integral_sub (hf.integrable _) (((mean_local s).integrable _).const_mul _),
    integral_const_mul,mean_centered,hc,mul_zero,sub_zero]

theorem residual_zero (h : Magnetic ν L K) (hs : 0 < s) (F : SpinConfiguration → ℝ) :
    L (residual L s F) = 0 := by
  rw [residual,map_sub,map_smul,mean_unit h hs,smul_eq_mul,mul_one,sub_self]

theorem coefficient_bound (h : Magnetic ν L K) (hs : 0 < s)
    (hf : SpinLocal (box s) F) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    |L F| * arm ν s ≤ K * M := by
  have hm := Observation.integral_abs_le_of_sq (hf.memLp_two ν.val) hM.le he
  apply (mul_le_mul_of_nonneg_right (h.bound _ hs F hf) (arm_pos ν s).le).trans
  rw [mul_right_comm _ _ (arm ν s)]
  change K / arm ν s * arm ν s * _ ≤ _
  rw [div_mul_cancel₀ _ (arm_pos ν s).ne']
  exact mul_le_mul_of_nonneg_left hm h.positive.le

def residualBound (A K : ℝ) := 2 + 2*A*K^2

theorem residualBound_pos (hA : 0 < A) (K : ℝ) : 0 < residualBound A K := by
  unfold residualBound
  positivity

theorem residual_second (h : Magnetic ν L K) (hs : 0 < s) (hA : 0 < A)
    (ha : WindowBound ν A) (hf : SpinLocal (box s) F) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, (residual L s F σ)^2 ∂ν.val.toMeasure) ≤ residualBound A K * M^2 := by
  have hm : L F ^ 2 * (∫ σ, (cellMean s σ)^2 ∂ν.val.toMeasure) ≤ A * (K*M)^2 := by
    apply (mul_le_mul_of_nonneg_left (mean_second ha hs) (sq_nonneg _)).trans
    have hu := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (arm_pos ν s).le)
      (coefficient_bound h hs hf hM he) 2
    rw [mul_pow,sq_abs,arm_sq] at hu
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu hA.le
  have hint := (hf.square.integrable ν.val).add
    (((mean_local s).square.integrable ν.val).const_mul (L F ^ 2))
  calc
    _ ≤ ∫ σ, 2 * (F σ ^ 2 + L F ^ 2 * (cellMean s σ)^2) ∂ν.val.toMeasure := by
      refine integral_mono ((residual_local L hf).square.integrable ν.val)
        (hint.const_mul _) ?_
      intro σ
      change (residual L s F σ)^2 ≤ 2 * (F σ ^ 2 + L F ^ 2 * (cellMean s σ)^2)
      rw [residual_apply]
      linarith only [sq_nonneg (F σ + L F * cellMean s σ)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (hf.square.integrable ν.val)
        (((mean_local s).square.integrable ν.val).const_mul _), integral_const_mul]
      unfold residualBound
      linarith only [hm,he]

end UniqueCFT.Report.Response.Block
end
