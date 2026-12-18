module

public import StressTensor.Local.Weak
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A magnetic Wick factor multiplies the masked likelihood. Transfer its
fourth-moment continuity using strong second-moment convergence of the
undifferentiated likelihood alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g q p d d' w w' : X → ℝ} {A B C η ε : ℝ}

theorem l2_root (hf : L2Bound μ f A) (hg : L2Bound μ g B)
    (hm : AEStronglyMeasurable q μ) (he : ∀ x, q x ^ 2 = f x * g x) :
    L2Bound μ q (Real.sqrt (A*B)) := by
  have hi : Integrable (fun x => q x ^ 2) μ := by
    simp_rw [he]
    exact hf.memLp.integrable_mul hg.memLp
  refine L2Bound.of_integral_le ((memLp_two_iff_integrable_sq hm).mpr hi) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (mul_nonneg hf.nonneg hg.nonneg)]
  simp_rw [he]
  exact (le_abs_self _).trans (pair_l2 hf hg)

theorem l2_product (hf : L2Bound μ (fun x => f x ^ 2) A)
    (hg : L2Bound μ (fun x => g x ^ 2) B) (mf : Measurable f) (mg : Measurable g) :
    L2Bound μ (fun x => f x * g x) (Real.sqrt (A*B)) :=
  l2_root hf hg (mf.mul mg).aestronglyMeasurable fun _ => mul_pow _ _ _

theorem l2_moment {n : ℕ} (hf : Measurable f)
    (h : RpowBound μ f ((n*2 : ℕ) : ℝ) A) :
    L2Bound μ (fun x => f x ^ n) (Real.sqrt A) := by
  have hi := h.integrable
  have hb := h.integral_le
  simp only [Real.rpow_natCast, pow_mul] at hi hb
  refine L2Bound.of_integral_le ((memLp_two_iff_integrable_sq
    (hf.pow_const n).aestronglyMeasurable).mpr hi) (Real.sqrt_nonneg _) ?_
  rwa [Real.sq_sqrt ((integral_nonneg (fun _ => sq_nonneg _)).trans hb)]

theorem l2_negative {n : ℕ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : RpowBound μ f (-((n*2 : ℕ) : ℝ)) A) :
    L2Bound μ (fun x => (f x ^ n)⁻¹) (Real.sqrt A) := by
  have hi := h.integrable
  have hb := h.integral_le
  simp only [Real.rpow_neg (hp _), Real.rpow_natCast, pow_mul, ← inv_pow _ 2] at hi hb
  refine L2Bound.of_integral_le ((memLp_two_iff_integrable_sq
    (hf.pow_const n).inv.aestronglyMeasurable).mpr hi) (Real.sqrt_nonneg _) ?_
  rwa [Real.sq_sqrt ((integral_nonneg (fun _ => sq_nonneg _)).trans hb)]

theorem l2_half [IsProbabilityMeasure μ] (hf : L2Bound μ (fun x => f x ^ 2) A)
    (hm : Measurable f) : L2Bound μ f (Real.sqrt A) := by
  have h : L2Bound μ (fun _ => 1) 1 :=
    L2Bound.of_integral_le (memLp_const _) zero_le_one (by simp)
  simpa only [mul_one] using
    l2_root hf h hm.aestronglyMeasurable (fun _ => (mul_one _).symm)

theorem l2_ratio (hd : L2Bound μ (fun x => d x ^ 8) A)
    (hw : L2Bound μ (fun x => w x ^ 4) B)
    (hp : L2Bound μ (fun x => (p x ^ 4)⁻¹) C)
    (md : Measurable d) (mw : Measurable w) (mp : Measurable p) :
    L2Bound μ (fun x => (d x * w x)^2 / p x) (Real.sqrt (B * Real.sqrt (A*C))) := by
  have h : L2Bound μ (fun x => d x ^ 4 * (p x ^ 2)⁻¹) (Real.sqrt (A*C)) := by
    apply l2_root hd hp (by fun_prop)
    intro x
    rw [mul_pow,inv_pow,← pow_mul,← pow_mul]
  apply l2_root hw h (((md.mul mw).pow_const 2).div mp).aestronglyMeasurable
  intro x
  rw [Pi.div_apply, Pi.mul_apply, div_pow, div_eq_mul_inv]
  ring

theorem l2_product_sub (hd : L2Bound μ (fun x => d x ^ 2) A)
    (hd' : L2Bound μ (fun x => d' x ^ 2) A)
    (hw : L2Bound μ (fun x => w x ^ 4) B)
    (mp : Measurable d) (mp' : Measurable d') (mw : Measurable w) (mw' : Measurable w')
    (hp : L2Bound μ (fun x => d x - d' x) η)
    (he : L2Bound μ (fun x => (w x - w' x)^2) ε) :
    L2Bound μ (fun x => d x * w x - d' x * w' x)
      (Real.sqrt (η * (Real.sqrt (A*B) + Real.sqrt (A*B))) + Real.sqrt (A*ε)) := by
  have hb (u : X → ℝ) (hm : Measurable u) (hu : L2Bound μ (fun x => u x ^ 2) A) :
      L2Bound μ (fun x => u x * w x ^ 2) (Real.sqrt (A*B)) := by
    apply l2_root hu hw (by fun_prop)
    intro x
    ring
  have h₁ : L2Bound μ (fun x => (d x - d' x) * w x)
      (Real.sqrt (η * (Real.sqrt (A*B) + Real.sqrt (A*B)))) := by
    apply l2_root hp ((hb d mp hd).sub (hb d' mp' hd')) (by fun_prop)
    intro x
    ring
  have h₂ := l2_product hd' he mp' (mw.sub mw')
  exact (h₁.add h₂).congr (Eventually.of_forall fun x => by ring)

end StressTensor.Local
end
