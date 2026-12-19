module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Basic

/-! Exterior magnetic configurations of all orders in the common open
boxes. Totality is expressed directly by real sphere pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace

abbrev Site := Σ n : ℕ, ↥(box n)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

def outer (y : Site) : Space (Probe.law η p) := exterior h p ha y.2.val

def Total : Prop :=
  ∀ x : Space (Probe.law η p), (∀ y : Site, ⟪outer h p ha y, x⟫_ℝ = 0) → x = 0

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

set_option pp.proofs true in
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.Site
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.Site
set_option pp.proofs true in
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.outer
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.outer
set_option pp.proofs true in
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.Total
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.Total
