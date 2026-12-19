module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear.Support
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear.Volume
import Mathlib.MeasureTheory.Integral.Prod

/-! The reflected magnetic kernel gives the exact Gram entry of any
two positive-time ordered words, with a jointly integrable density. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

local notation "θ" => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {K : CorrelationKernel}

/-- The integral over the product is absolutely convergent and the
outer variable belongs to the reflected block. -/
theorem word_inner_integral (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (u : OrderedTest n) (v : OrderedTest m) :
    Integrable (fun p : Config 2 n × Config 2 m =>
      (wardProduct u.f p.1 : ℂ) * (wardProduct v.f p.2 : ℂ) *
        (K (n + m) (Fin.append (fun i => θ (p.1 i)) p.2) : ℂ)) volume ∧
    ⟪(Wick.actualPair h.2.1.reconstruction).word u,
      (Wick.actualPair h.2.1.reconstruction).word v⟫_ℂ =
      ∫ x : Config 2 n, ∫ y : Config 2 m, (wardProduct u.f x : ℂ) * (wardProduct v.f y : ℂ) *
        (K (n + m) (Fin.append (fun i => θ (x i)) y) : ℂ) := by
  obtain ⟨hi,he⟩ := integral_wardProduct hK (reflected_compact u v) (reflected_injective u v)
  let F (q : Config 2 (n+m)) := ((K (n+m) q * wardProduct (Wick.reflectedTests u v) q : ℝ) : ℂ)
  let A (p : Config 2 n × Config 2 m) := Fin.append (fun i => θ (p.1 i)) p.2
  have hA : MeasurePreserving A := reflected_append_volume
  have hF : Integrable F volume := hi.ofReal
  have hG : Integrable (F ∘ A) volume := hA.integrable_comp_of_integrable hF
  have hw : (∫ p : Config 2 n × Config 2 m, (F ∘ A) p) = ∫ q, F q := by
    have hm : AEStronglyMeasurable F (volume.map A) := by
      rw [hA.map_eq]
      exact hF.aestronglyMeasurable
    exact (integral_map hA.measurable.aemeasurable hm).symm.trans (by rw [hA.map_eq])
  have hprod : (F ∘ A) = fun p : Config 2 n × Config 2 m =>
      (wardProduct u.f p.1 : ℂ) * (wardProduct v.f p.2 : ℂ) *
        (K (n + m) (Fin.append (fun i => θ (p.1 i)) p.2) : ℂ) := by
    funext p
    simp only [Function.comp_apply, F, A]
    rw [reflected_weight, Complex.ofReal_mul, Complex.ofReal_mul,
      mul_comm]
  rw [hprod] at hG hw
  refine ⟨hG, ?_⟩
  rw [Wick.Pair.inner_word _ (Wick.partner_spec h.2.1.reconstruction), ← he,
    ← integral_complex_ofReal, ← integral_prod _ hG]
  exact hw.symm

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
