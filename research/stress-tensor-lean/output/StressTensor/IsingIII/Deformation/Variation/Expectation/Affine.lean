module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
import UniqueCFT.Conformal.VariationExpectation
import StressTensor.Ward.Contact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact cylinder along an affine line of magnetic tests has an
integrable derivative. The majorant depends only on the direction,
whose first moment exists in each of the finitely many coordinates. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n : ℕ}

theorem integrable_cylinder {G : (Fin n → ℝ) → ℝ} (hs : Continuous G)
    (hc : HasCompactSupport G) {A : TemperedField → Fin n → ℝ} (ha : Continuous A) :
    Integrable (fun ψ => G (A ψ)) μ.toMeasure := by
  obtain ⟨C,hC⟩ := hs.bounded_above_of_compact_support hc
  exact (integrable_const C).mono' (hs.comp ha).aestronglyMeasurable
    (Eventually.of_forall fun ψ => hC (A ψ))

/-- Differentiation on the tangent line requires only a first moment
of the sampled direction, with no spatial separation. -/
theorem affine_expectation (h : IsMagneticCFTLimit ν z μ R Δ)
    (f g : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ) (hs : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) :
    Integrable (fun ψ : TemperedField =>
      fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (g i))) μ.toMeasure ∧
    HasDerivAt (fun r : ℝ => ∫ ψ : TemperedField,
      G ((fun i => ψ (f i)) + r • (fun i => ψ (g i))) ∂μ.toMeasure)
      (∫ ψ : TemperedField, fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (g i)) ∂μ.toMeasure) 0 := by
  let Y (ψ : TemperedField) := fun i => ψ (g i)
  let A (r : ℝ) (ψ : TemperedField) := (fun i => ψ (f i)) + r • Y ψ
  have hY : Continuous Y := continuous_pi fun i => continuous_eval_const (g i)
  have hi : Integrable Y μ.toMeasure :=
    Integrable.of_eval fun i => (Ward.integrable_products h.1).eval (g i)
  have hA (r : ℝ) : Continuous (A r) :=
    (continuous_pi fun i => continuous_eval_const (f i)).add (hY.const_smul r)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hd (ψ : TemperedField) (r : ℝ) :
      HasDerivAt (fun s => G (A s ψ)) (fderiv ℝ G (A r ψ) (Y ψ)) r := by
    have hl : HasDerivAt (fun s => A s ψ) (Y ψ) r := by
      simpa only [one_smul] using
        ((hasDerivAt_id' r).smul_const (Y ψ)).const_add (fun i => ψ (f i))
    exact (hs.differentiable (by simp) (A r ψ)).hasFDerivAt.comp_hasDerivAt r hl
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.toMeasure) (F := fun r ψ => G (A r ψ))
    (F' := fun r ψ => fderiv ℝ G (A r ψ) (Y ψ))
    (bound := fun ψ => (L : ℝ) * ‖Y ψ‖) (s := Set.univ) (x₀ := (0 : ℝ)) univ_mem
    (Eventually.of_forall fun r => (hs.continuous.comp (hA r)).aestronglyMeasurable)
    (integrable_cylinder hs.continuous hc (hA 0))
    ((((hs.continuous_fderiv (by simp)).comp (hA 0)).clm_apply hY).aestronglyMeasurable)
    (Eventually.of_forall fun ψ r _ => (fderiv ℝ G (A r ψ)).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ hL) (Y ψ))
    (hi.norm.const_mul _) (Eventually.of_forall fun ψ r _ => hd ψ r)
  simpa only [A,Y,zero_smul,add_zero] using ht

end StressTensor.IsingIII.Deformation.Variation
