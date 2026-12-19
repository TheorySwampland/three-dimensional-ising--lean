module

public import StressTensor.IsingIII.RadialSpin.Odd.Strain.Window
public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Append
public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Separation

/-! The dilation flux between the two magnetic products equals the
Ward charge of the same separated kernel in magnetic variance units. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Density (magneticProduct)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    {χ : RealTest} {r t s : ℝ} {n m : ℕ} {y : Config 2 n} {z' : Config 2 m}

/-- The inner and outer groups have independent radii. Every point in
the support of the strain stays separated from both groups. -/
theorem dilation_charge
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hK : Joint.Represents (data h p ha W) K)
    (hχ : Cutoff χ) (hy : FlowGroup y r (inside (1/16))) (hz : FlowGroup z' t (outside 1))
    (hs : 0 < s) (hs' : s ≤ 1/1024) :
    dilation ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      (entries W) s χ
      (magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        (magnet h p) (magnet_facts h p ha).2.2.1 y r)
      (magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        (magnet h p) (magnet_facts h p ha).2.2.1 z' t) =
        (Joint.probeScale η p)⁻¹ ^ (n+m) *
          WardCharge.charge (k := 0) K Fin.elim0 (Fin.append y z') Fin.elim0 χ 0 := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hm := (magnet_facts h p ha).2.2.1
  exact dilation_charge_of_product h p ha hW hc hK hχ.compact (Fin.append y z') _
    (flow_radius_pos hy hz) (flow_radius_apart hy hz) hs
    (fun _ hx => flow_radius_window hy hz hs' (hχ.strain_support 0 hx))
    (flow_product_ae hμ (Probe.scale h p) hm y z' r t)

end StressTensor.IsingIII.RadialSpin.Odd
