module

public import StressTensor.Probe.Law

/-! Return a bounded shell representative to the physical field law.
Rescaling the field multiplies a degree m monomial by the m-th power
of the inverse probe scale, exactly the factor in the shell formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory StressTensor.Joint
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- A single pullback of the representative works for every magnetic
monomial. Boundedness gives integrability under the original law. -/
theorem represents_in_law (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest)
    {Z : TemperedField → ℝ} (hz : Measurable Z) {B : ℝ} (hb : ∀ φ, |Z φ| ≤ B)
    {m : ℕ} (f : Fin m → RealTest) {q : ℝ}
    (he : (probeScale η p)⁻¹ ^ m * q =
      ∫ ψ, Z ψ * (∏ i, ψ (f i)) ∂(Probe.law η p).toMeasure) :
    Integrable (fun φ : TemperedField =>
      Z ((probeScale η p)⁻¹ • φ) * ∏ i, φ (f i)) η.toMeasure ∧
    (∫ φ, Z ((probeScale η p)⁻¹ • φ) * ∏ i, φ (f i) ∂η.toMeasure) = q := by
  have hm : Measurable (fun φ : TemperedField => (probeScale η p)⁻¹ • φ) :=
    (continuous_const_smul _).measurable
  have hf : Measurable (fun φ : TemperedField => ∏ i, φ (f i)) :=
    (continuous_finsetProd _ fun i _ => continuous_eval_const _).measurable
  refine ⟨(h.1.2 m f).1.bdd_mul (hz.comp hm).aestronglyMeasurable
    (.of_forall fun φ => hb _), ?_⟩
  rw [Probe.law, ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun ψ => Z ψ * ∏ i, ψ (f i)) hm.aemeasurable (hz.mul hf).aestronglyMeasurable] at he
  apply mul_left_cancel₀ (pow_ne_zero m (inv_ne_zero (Probe.probeScale_pos h p).ne'))
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun φ => ?_)
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
  exact mul_left_comm _ _ _

end StressTensor.IsingIII.WardCharge.Observable
end
