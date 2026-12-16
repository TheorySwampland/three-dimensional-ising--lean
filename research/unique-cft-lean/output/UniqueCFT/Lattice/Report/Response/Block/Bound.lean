module

public import UniqueCFT.Lattice.Report.Response.Block.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform mean-square rate for the deterministic part of a local
block report. The same constant applies to every fine cell width and
every input reading under the given moment bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Seam (cell)

variable {ν : CriticalState} {s n : ℕ} {A r M K θ : ℝ} {f : RealTest}
    {L : Functional} {F : SpinConfiguration → ℝ}

theorem square_add_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → ℝ}
    (hu : MemLp U 2 μ) (hv : MemLp V 2 μ) {a b : ℝ}
    (h₁ : (∫ x, (U x)^2 ∂μ) ≤ a) (h₂ : (∫ x, (V x)^2 ∂μ) ≤ b) :
    (∫ x, (U x + V x)^2 ∂μ) ≤ 2 * (a+b) := by
  have hi := hu.integrable_sq
  have hj := hv.integrable_sq
  calc
    _ ≤ ∫ x, 2 * ((U x)^2 + (V x)^2) ∂μ := by
      refine integral_mono (hu.add hv).integrable_sq ((hi.add hj).const_mul _) ?_
      intro x
      change (U x + V x)^2 ≤ 2 * ((U x)^2 + (V x)^2)
      linarith only [sq_nonneg (U x - V x)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hj]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le_two

namespace Parameter

variable (P : Parameter ν L)

def windowConstant (A K : ℝ) (f : RealTest) :=
  2 * (27 * P.rowConstant * (supBound f)^2 * residualBound A K +
    A * (slope f : ℝ)^2 * K^2)

theorem windowConstant_nonneg (hA : 0 < A) (K : ℝ) (f : RealTest) :
    0 ≤ P.windowConstant A K f := by
  have := P.rowConstant_pos
  have := residualBound_pos hA K
  unfold windowConstant
  positivity

theorem residual_sample (h : Magnetic ν L K) (ha : WindowBound ν A) (hA : 0 < A)
    (hs : 0 < s) (hn : 0 < n) (f : RealTest)
    (hF : SpinLocal (box s) F) (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, (coarseFactor ν s n * sample s (cell n 0) (weight n f) (residual L s F) σ)^2
      ∂ν.val.toMeasure) ≤
      27 * P.rowConstant * (supBound f)^2 * residualBound A K * M^2 * (n:ℝ)^(-P.exponent) := by
  have hp := residualBound_pos hA K
  have hb : 0 ≤ supBound f := apply_nonneg _ _
  have hu : (∫ σ, (residual L s F σ)^2 ∂ν.val.toMeasure) ≤ (Real.sqrt (residualBound A K)*M)^2 := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact residual_second h hs hA ha hF hM he
  apply (P.sample_bound hs hn (cell_subset n) (fun i _ => weight_le n f i)
    hb (residual_local L hF) (residual_zero h hs F) (residual_centered L hF hc)
    (mul_pos (Real.sqrt_pos.mpr hp) hM) hu).trans_eq
  rw [mul_pow, Real.sq_sqrt hp.le]
  ring

theorem defect_bound (h : Magnetic ν L K) (ha : WindowBound ν A) (hA : 0 < A)
    (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (hF : SpinLocal (box s) F) (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, (defect ν L s n f F σ)^2 ∂ν.val.toMeasure) ≤
      P.windowConstant A K f * M^2 * (n:ℝ)^(-P.exponent) := by
  have hi := (sample_local s (cell n 0) (weight n f) (residual_local L hF)).memLp_two ν.val
  have hj := (meshError_local ν s n f).memLp_two ν.val
  simp_rw [defect_split ν L hs hn hr hf]
  refine (square_add_bound (hi.const_mul (coarseFactor ν s n))
    (hj.const_mul (coefficient ν L s F))
    (P.residual_sample h ha hA hs hn f hF hc hM he)
    (weighted_mesh_second h ha hA hs hn P.exponent_le f hF hM he)).trans_eq ?_
  unfold windowConstant
  ring

end Parameter

end UniqueCFT.Report.Response.Block
end
