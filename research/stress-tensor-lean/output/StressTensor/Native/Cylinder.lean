module

public import StressTensor.Native.Test
public import StressTensor.Kernel.Remote

/-! Scalars tested on the original lattice. The limit on the right uses
only the response transported to the unit ball. It does not mention
a choice of magnetic coupling or a lattice stress estimator. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open MeasureTheory KernelScale

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    (P : Response hμ hs) (hcf : IsConformalField μ Δ) (Q : Response hμ hcf.1)
    {ρ : ℝ} {x : Point 2} {b : ℕ → ℝ} {A : Tensor}
    {F : ℕ → SpinConfiguration → ℝ}

def TestLimit (b : ℕ → ℝ) (F : ℕ → SpinConfiguration → ℝ) (x : Point 2)
    (hρ : 0 < ρ) (A : Tensor) : Prop :=
  ∀ (k : ℕ) (f : Fin k → RealTest) (g : (Fin k → ℝ) → ℝ) (C : ℝ),
    (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ {v | ρ < dist v x}) →
    Continuous g → (∀ v, |g v| ≤ C) →
    ∀ (G : Ambient μ) (_ : G =ᵐ[μ.toMeasure] cylinderTest f g)
      (hG : G ∈ localSpace μ (outsideAt x ρ)),
    Tendsto (fun n => ∫ σ, F n σ * cylinderTest f g
      (normalizedMagnetization ν p (b n) σ) ∂ν.val.toMeasure) atTop
      (𝓝 (P.readAt A hρ hG))

theorem test_iff (V : Point 2 → ℝ → Ambient μ) (hρ : 0 < ρ) :
    Q.TestLimit b F x hρ A ↔
    Kernel.ExteriorTests ν p b F μ {v | ρ < dist v x} ((Q.data V).stress x ρ A) := by
  have he {k : ℕ} (f : Fin k → RealTest) (g : (Fin k → ℝ) → ℝ)
      {G : Ambient μ} (hg : G =ᵐ[μ.toMeasure] cylinderTest f g)
      (hG : G ∈ space μ {v | ρ < dist v x}) :
      Q.readAt A hρ (outside_ball hG) =
        ∫ ω, (Q.data V).stress x ρ A ω * cylinderTest f g ω ∂μ.toMeasure := by
    rw [Q.readAt_stress hcf V A hρ hG, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with ω hw
    rw [Real.inner_apply, hw, mul_comm]
  constructor
  · intro h k f g C hf hc hb
    let G := boundedSample μ.toMeasure measurable_id (boundedCylinder f hc hb)
    have hg : G =ᵐ[μ.toMeasure] cylinderTest f g :=
      boundedSample_ae measurable_id (boundedCylinder f hc hb)
    have hG := Kernel.cylinder_mem (V := {v | ρ < dist v x}) (μ := μ) (v := G)
      ⟨k,f,g,C,hf,hc,hb,hg⟩
    rw [← he f g hg hG]
    exact h k f g C hf hc hb G hg (outside_ball hG)
  intro h k f g C hf hc hb G hg hG
  have hG' := Kernel.cylinder_mem (V := {v | ρ < dist v x}) (μ := μ) (v := G)
    ⟨k,f,g,C,hf,hc,hb,hg⟩
  rw [he f g hg hG']
  exact h k f g C hf hc hb

end Response
end StressTensor.Native
end
