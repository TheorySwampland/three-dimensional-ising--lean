module

public import StressTensor.Probe.Raw.Limit
public import StressTensor.Unit.Witness

/-! A signed, nonvanishing exterior measurement supplies the raw field
of a cell witness. The cell stability and its own limit remain explicit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Detector

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel Cell window)
open StressTensor.Joint (probeScale StressAt)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {z : ℝ → NormalizationFactor}
    {μ η : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {L : ℝ → ℝ × ℝ}
    {B : Lower.Insertion η} {j : Channel} (D : Detector B j)

theorem scaled_ne (hw : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    probeScale μ p ^ 2 * D.value ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (probeScale_pos hw p).ne') D.value_ne

variable (h : IsFullScalingLimit ν p η) (hw : IsMagneticCFTLimit ν z μ R Δ)
    (hs : StressAt ν p η L B)

include h hw hs

theorem raw_limit :
    Tendsto (fun S => window ν z D.ρ D.f S j.raw / j.amount (L S)) atTop
      (𝓝 (-(probeScale μ p ^ 2 * D.value))) :=
  Probe.raw_limit j h hw hs D.inner D.family D.outer

theorem raw_inner (hm : Lower.Magnetic η Δ) :
    Tendsto (fun S => window ν z D.ρ D.f S j.raw / j.amount (L S)) atTop
      (𝓝 (-(probeScale μ p ^ 2 * ∫ x,
        D.ρ x * ⟪B x (1/4) j.polarization, hm.vector (D.f 0) (D.f 1)⟫))) := by
  rw [← D.value_eq hm (raw_linear h hs)]
  exact D.raw_limit h hw hs

theorem eventually_nonzero :
    ∀ᶠ S in atTop, window ν z D.ρ D.f S j.raw ≠ 0 ∧ j.amount (L S) ≠ 0 := by
  filter_upwards [(D.raw_limit h hw hs).eventually_ne (neg_ne_zero.mpr (D.scaled_ne hw p))]
    with S hS
  exact ⟨fun he => hS (by rw [he, zero_div]), fun he => hS (by rw [he, div_zero])⟩

variable (A : Cell) (τ : ℝ)
    (change : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ S in atTop, ∀ T, S ≤ T → T ≤ 2 * S →
      |window ν z D.ρ D.f S (A.value T) - window ν z D.ρ D.f S (A.value S)| ≤ M * S ^ (-τ))

/-- The equality of the two magnetic units contributes a square factor.
No positivity of the microscopic stress normalization is assumed here. -/
def witness (change : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ S in atTop, ∀ T, S ≤ T → T ≤ 2 * S →
      |window ν z D.ρ D.f S (A.value T) - window ν z D.ρ D.f S (A.value S)| ≤ M * S ^ (-τ))
    (lim : Tendsto (fun S => window ν z D.ρ D.f S (A.value S)) atTop
      (𝓝 (probeScale μ p ^ 2 * D.value))) :
    A.Witness ν z L j τ where
  m := 2
  ρ := D.ρ
  f := D.f
  family := D.family
  inner := D.inner
  outer := D.outer
  value := probeScale μ p ^ 2 * D.value
  nonzero := D.scaled_ne hw p
  change := change
  limit := lim
  raw := D.raw_limit h hw hs

def witness_of_pair (hm : Lower.Magnetic η Δ)
    (lim : Tendsto (fun S => window ν z D.ρ D.f S (A.value S)) atTop
      (𝓝 (probeScale μ p ^ 2 * ∫ x,
        D.ρ x * ⟪B x (1/4) j.polarization, hm.vector (D.f 0) (D.f 1)⟫))) :
    A.Witness ν z L j τ :=
  D.witness h hw hs A τ change (by rwa [D.value_eq hm (raw_linear h hs)])

end StressTensor.Probe.Detector
end
