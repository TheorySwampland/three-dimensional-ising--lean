module

public import UniqueCFT.Lattice.Report.Response.Block.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square of a predicted magnetic reading is a statistic of
the letters alone. Its unconditional mean recovers the reference
gain at a uniform power rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter MeasureTheory Mixing QFTModel.Ising3D
open Response.Block (target unit U entries squareError target_local error_local)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r δ : ℝ}

namespace Response.Block

theorem target_unit (hu : 0 < unit ν p n) :
    (∫ σ, (target ν p n p.test σ)^2 ∂ν.val.toMeasure) = 1 := by
  change (∫ σ, ((unit ν p n)⁻¹ * rawMagnetization (n:ℝ)⁻¹ σ p.test)^2 ∂ν.val.toMeasure) = 1
  have he : (∫ σ, (rawMagnetization (n:ℝ)⁻¹ σ p.test)^2 ∂ν.val.toMeasure) =
      (unit ν p n)^2 := (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  simp only [mul_pow, integral_const_mul, he, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hu).ne']

theorem square_change (hd : 0 < δ) (u v : ℝ) :
    δ * |u^2 - v^2| ≤ (δ + 1) * (u - v)^2 + δ^2 * v^2 := by
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (u - v + δ*v), mul_nonneg hd.le (sq_nonneg (u-v))]
  · linarith only [sq_nonneg (u - v - δ*v)]

theorem mean_square_change {A : Type*} [Fintype A] (q : Law A) (hd : 0 < δ)
    (g : ℝ) (u : A → ℝ) (v : ℝ) :
    δ * |g^2 * q.mean (fun x => (u x)^2) - v^2| ≤
      (δ + 1) * q.mean (fun x => (g * u x - v)^2) + δ^2 * v^2 := by
  have he : g^2 * q.mean (fun x => (u x)^2) - v^2 =
      q.mean (fun x => (g * u x)^2 - v^2) := by
    simp only [Law.mean_sub,mul_pow,Law.mean_const,Law.mean_const_mul]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (q.abs_mean_le _) hd.le).trans
  have h := q.mean_mono fun x => square_change hd (g * u x) v
  rw [Law.mean_add, Law.mean_const_mul, Law.mean_const_mul, Law.mean_const] at h
  exact h

end Response.Block

namespace Allowed

variable (W : Allowed P s)

def second (n : ℕ) := ((entries W.copies n).law ν.val).mean
  (fun x => (U n p.test P.menu.mark x)^2)

theorem second_nonneg (n : ℕ) : 0 ≤ W.second n := Law.mean_nonneg _ fun _ => sq_nonneg _

theorem second_change (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (hu : 0 < unit ν p (s*n))
    (hd : 0 < δ) (g : ℝ) :
    δ * |g^2 * W.second n - 1| ≤ (δ + 1) * squareError ν p s n W.copies P.menu.mark p.test g +
      δ^2 := by
  let u := U n p.test P.menu.mark
  let v := target ν p (s*n) p.test
  let q := (entries W.copies n).kernel
  have hv : Integrable (fun σ => (v σ)^2) ν.val.toMeasure :=
    (target_local ν p W.pos hn hr hf).square.integrable _
  have hq := ((entries W.copies n).mean_local (fun x => (u x)^2)).integrable ν.val
  have he := (error_local ν p W.pos hn hr hf W.copies P.menu.mark g (fun z => z^2)).integrable ν.val
  have ht : (∫ σ, (v σ)^2 ∂ν.val.toMeasure) = 1 := Response.Block.target_unit hu
  have h : g^2 * W.second n - 1 =
      ∫ σ, g^2 * (q σ).mean (fun x => (u x)^2) - (v σ)^2 ∂ν.val.toMeasure := by
    rw [integral_sub (hq.const_mul _) hv, integral_const_mul, ht, second, Instrument.law_mean]
  rw [h]
  apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hd.le).trans
  rw [← integral_const_mul]
  have hle := integral_mono_of_nonneg (μ := ν.val.toMeasure)
    (.of_forall fun σ => mul_nonneg hd.le (abs_nonneg _))
    ((he.const_mul (δ + 1)).add (hv.const_mul (δ^2)))
    (.of_forall fun σ => Response.Block.mean_square_change (q σ) hd g u (v σ))
  refine hle.trans_eq ?_
  refine (integral_add (he.const_mul (δ + 1)) (hv.const_mul (δ^2))).trans ?_
  rw [integral_const_mul,integral_const_mul, ht,mul_one]
  rfl

theorem second_close (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (hu : 0 < unit ν p (s*n))
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : squareError ν p s n W.copies P.menu.mark p.test (W.referenceGain n) ≤ δ^2) :
    |(W.referenceGain n)^2 * W.second n - 1| ≤ 3*δ := by
  apply le_of_mul_le_mul_left _ hd
  apply (W.second_change hn hr hf hu hd _).trans
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ δ + 1)
  linarith only [h,mul_le_mul_of_nonneg_right hd' (sq_nonneg δ)]

end Allowed

end UniqueCFT.Report
end
