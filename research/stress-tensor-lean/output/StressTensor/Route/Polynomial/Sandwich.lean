module

public import StressTensor.Route.Polynomial.Infinite
public import StressTensor.Route.Polynomial.Weight
public import StressTensor.Route.Geometry.Main
import StressTensor.Route.Sign
import NonzeroQFT.BalancedLowerActual
import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Algebra.QuadraticDiscriminant

/-! A signed pair of positive chamber observables induces a positive
functional on the squared amplitudes. The mixed Cauchy inequality follows
before taking any scaling limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology

variable {f : Fold} {F G W : SpinConfiguration → ℝ}

theorem ReadsSquares.eventually_invariant (h : ReadsSquares f W) :
    ∀ᶠ R in atTop, ∀ σ τ : BoxConfig R,
      (∀ x, Valid f R x → ∀ c : Color, Y f R x c σ ^ 2 = Y f R x c τ ^ 2) →
        W (extend R σ) = W (extend R τ) := by
  obtain ⟨S, hs⟩ := h
  filter_upwards [eventually_subset_box S] with R hR
  intro σ τ he
  apply hs
  intro x hx hv i
  rw [Yinf_extend (hR hx), Yinf_extend (hR hx)]
  exact he x ⟨hv, hR hx⟩ i

namespace InfiniteGood

theorem nonneg (h : InfiniteGood f F) (ν : CriticalState) (E : ∀ R, Edges f R)
    (hw : ReadsSquares f W) (hn : ∀ σ, 0 ≤ W σ) :
    0 ≤ ∫ σ, F σ * W σ ∂ν.val.toMeasure := by
  obtain ⟨S, hS⟩ := h.finite
  obtain ⟨T, hT⟩ := hw.finite
  apply ge_of_tendsto (tendsto_pair_local ν hS hT)
  filter_upwards [h.finite_good, hw.eventually_invariant] with R hR hI
  have hc : 0 < criticalBeta := ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_pos
  have hp := (hR.mul (weight_good (E R) hc)).nonneg
    (G := fun σ => W (extend R σ)) (fun _ => hn _) hI
  apply div_nonneg _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simpa only [mul_right_comm _ (weight criticalBeta .free _)] using hp

theorem mean_nonneg (h : InfiniteGood f F) (ν : CriticalState) (E : ∀ R, Edges f R) :
    0 ≤ ∫ σ, F σ ∂ν.val.toMeasure := by
  simpa only [mul_one] using h.nonneg ν E (.const 1) (fun _ => zero_le_one)

theorem sq_le (h : InfiniteGood f F) (ν : CriticalState) (E : ∀ R, Edges f R)
    (hw : ReadsSquares f W) :
    (∫ σ, F σ * W σ ∂ν.val.toMeasure) ^ 2 ≤
      (∫ σ, F σ ∂ν.val.toMeasure) * ∫ σ, F σ * W σ ^ 2 ∂ν.val.toMeasure := by
  obtain ⟨S, hS⟩ := h.finite
  obtain ⟨T, hT⟩ := hw.finite
  have hi := hS.integrable ν.val
  have hj := (hS.product hT).integrable ν.val
  have hk := (hS.product hT.square).integrable ν.val
  have hp (b : ℝ) : 0 ≤
      (∫ σ, F σ ∂ν.val.toMeasure) * (b * b) +
      (2 * (∫ σ, F σ * W σ ∂ν.val.toMeasure)) * b +
        (∫ σ, F σ * W σ ^ 2 ∂ν.val.toMeasure) := by
    have hh := h.nonneg ν E (hw.map (fun t => (b + t) ^ 2)) (fun _ => sq_nonneg _)
    refine hh.trans_eq ?_
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const]
    have h₁ := hi.mul_const (b * b)
    have h₂ := (hj.const_mul 2).mul_const b
    have h₁₂ : Integrable (fun σ => F σ * (b * b) + 2 * (F σ * W σ) * b) ν.val.toMeasure :=
      h₁.add h₂
    rw [← integral_add h₁ h₂, ← integral_add h₁₂ hk]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    ring
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

/-- The two endpoint readings can be chosen independently. -/
theorem pair_sq_le (hf : InfiniteGood f F) (hg : InfiniteGood f G) (ν : CriticalState)
    (E : ∀ R, Edges f R) (hw : ReadsSquares f W) :
    (∫ σ, F σ * G σ * W σ ∂ν.val.toMeasure) ^ 2 ≤
      (∫ σ, F σ * G σ ∂ν.val.toMeasure) * ∫ σ, F σ * G σ * W σ ^ 2 ∂ν.val.toMeasure :=
  (hf.mul hg).sq_le ν E hw

theorem affine_square (hf : InfiniteGood f F) (hg : InfiniteGood f G) (ν : CriticalState)
    (E : ∀ R, Edges f R) (hw : ReadsSquares f W) (b : ℝ) :
    0 ≤ ∫ σ, F σ * G σ * (b + W σ) ^ 2 ∂ν.val.toMeasure :=
  (hf.mul hg).nonneg ν E (hw.map (fun t => (b + t) ^ 2)) (fun _ => sq_nonneg _)

end InfiniteGood
end StressTensor.Route
end
