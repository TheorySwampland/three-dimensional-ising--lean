module

public import StressTensor.Affine.FamilyForecast
public import StressTensor.Affine.Reading

/-! A common regime for the entire family of power-width observations,
the conditional estimates and their limits along the physical mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Regime)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ}

theorem family_power (ν : CriticalState) (hδ : 0 < δ) :
    ∃ η κ l ω τ : ℝ, Uniform ν η κ ∧ Regime l ω δ τ ∧ ω < δ / (2 * (3 + δ)) ∧
      τ < l*η ∧ τ < (1-l)*κ - 4*l ∧ Family.JointBound ν l ω τ ∧ Family.Forecast ν l ω τ := by
  obtain ⟨η,κ,hη,hκ,hx⟩ := Family.rates ν
  obtain ⟨l,ω,τ,hr,hw,ht,hk⟩ := Unit.exists_regime hδ hκ hη
  have hj := Family.joint hx hη hκ hr ht.le hk.le
  exact ⟨η,κ,l,ω,τ,Family.uniform hx hη hκ,hr,hw,ht,hk,hj,hj.forecast hr⟩

/-- The order of quantification keeps the physical field witness and
the family of exterior bounds fixed while arbitrary magnetic products
and constant trace-free matrices are tested. -/
theorem family_reading (h : IsMagneticCFTLimit ν z μ W Δ) (hδ : 0 < δ) :
    ∃ η κ l ω τ : ℝ, Experiment.Centered ν z η κ ∧ Regime l ω δ τ ∧
      ω < δ / (2 * (3 + δ)) ∧ τ < l*η ∧ τ < (1-l)*κ - 4*l ∧
      (∀ A, (profile ν l ω A).Size ν l ω) ∧ Family.Forecast ν l ω τ ∧
      ∀ (m : ℕ) (ρ : RealTest) (A : Tensor) (f : Fin m → RealTest),
        Family.Small ρ → IsCompactFamily f →
        (∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) → A.trace = 0 →
        Tendsto (fun R => Unit.window ν z ρ f R ((profile ν l ω A).value R))
          atTop (𝓝 (Experiment.reading ν z m (fun x => ρ x • A) f)) := by
  obtain ⟨η,κ,l,ω,τ,hu,hr,hw,ht,hk,_,hf⟩ := family_power ν hδ
  exact ⟨η,κ,l,ω,τ,hu.centered h,hr,hw,ht,hk,fun A => actual_size ν A hr,hf,
    fun _ _ _ _ hi hF ho ha => hu.power_reading h hi hF ho ha hr hk.le⟩

end StressTensor.Affine
end
