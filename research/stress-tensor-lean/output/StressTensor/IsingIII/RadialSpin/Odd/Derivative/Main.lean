module

public import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Line
public import StressTensor.Ward.Test
public import UniqueCFT.Conformal.Radial.LineGeometry
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Weak divergence of a radial current. The separated product is
differentiated only on the support of the scalar test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- Move one coordinate derivative from a compact test to the
corresponding degree-raised state. -/
theorem insert_parts {d r b : ℝ} {u : Space μ} {F : Ambient μ}
    (hu : Mode hcf.1 d u) (hr : 0 < r) (hb : r < b) (i : Fin 3)
    (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hF : ∀ x ∈ tsupport ⇑f, F ∈ localSpace μ (outsideAt x b)) :
    (∫ x, ⟪insertAt hμ hcf.1 d u x r, F⟫ * partialTest i f x) =
      -(∫ x, ⟪insertAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d (axis i) u) x r, F⟫ * f x) := by
  let P := fun x => ⟪insertAt hμ hcf.1 d u x r, F⟫
  let Q := fun x => ⟪insertAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d (axis i) u) x r, F⟫
  have hp : Continuous P := (insert_continuous hμ hcf.1 d u r).inner continuous_const
  have hq : Continuous Q := (insert_continuous hμ hcf.1 (d+1) _ r).inner continuous_const
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := axis i)
    (f := P) (f' := Q) (g := ⇑f) (g' := ⇑(partialTest i f))
    ((hq.mul f.continuous).integrable_of_hasCompactSupport hf.mul_left)
    ((hp.mul (partialTest i f).continuous).integrable_of_hasCompactSupport
      (Ward.partial_compact i hf).mul_left)
    ((hp.mul f.continuous).integrable_of_hasCompactSupport hf.mul_left)
    (fun x hx => insert_line_deriv hμ hcf hu hr hb (hF x hx) (axis i)) ?_
  intro x _
  rw [Ward.partial_apply]
  exact (f.differentiable x).hasFDerivAt.hasLineDerivAt (axis i)

/-- A vanishing sum of descendants gives weak conservation of all
separated pairings with the same exterior reading. -/
theorem weak_divergence {d : ℝ} (u : Fin 3 → Space μ) (hu : ∀ i, Mode hcf.1 d (u i))
    (hd : (∑ i, descendant hμ hcf.1 d (axis i) (u i)) = 0)
    {F : Ambient μ} {r : ℝ} (hr : 0 < r) (f : RealTest)
    (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hF : ∀ x ∈ tsupport ⇑f, F ∈ localSpace μ (outsideAt x (2*r))) :
    (∑ i, ∫ x, ⟪insertAt hμ hcf.1 d (u i) x r, F⟫ * partialTest i f x) = 0 := by
  let v := fun i => descendant hμ hcf.1 d (axis i) (u i)
  have hv : ∑ i, v i = 0 := hd
  have hi (i) : Integrable (fun x => ⟪insertAt hμ hcf.1 (d+1) (v i) x r, F⟫ * f x) volume :=
    (((insert_continuous hμ hcf.1 (d+1) (v i) r).inner (𝕜 := ℝ) continuous_const).mul
      f.continuous).integrable_of_hasCompactSupport hf.mul_left
  have hz (x : Point 2) : (∑ i, ⟪insertAt hμ hcf.1 (d+1) (v i) x r, F⟫ * f x) = 0 := by
    rw [← Finset.sum_mul, ← sum_inner]
    simp only [insertAt, ← Finset.smul_sum, ← map_sum, ← Submodule.coe_sum, hv,
      Submodule.coe_zero, map_zero, smul_zero, inner_zero_left, zero_mul]
  have hb : r < 2*r := by rw [two_mul]; exact lt_add_of_pos_right _ hr
  simp_rw [fun i => insert_parts hμ hcf (hu i) hr hb i f hf hF]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hz, integral_zero, neg_zero]

end StressTensor.IsingIII.RadialSpin.Odd
end
