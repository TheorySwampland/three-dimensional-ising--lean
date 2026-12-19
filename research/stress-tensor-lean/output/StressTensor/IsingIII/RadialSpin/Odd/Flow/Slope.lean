module

public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Move
public import StressTensor.IsingIII.RadialSpin.Odd.Reading.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Main

/-! The Ward charge acts on the same magnetic products as the radial
slope. Each slot contributes one conversion from the physical unit.
The inner and outer families can use different radii. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation Density
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    {ℓ : ℝ × ℝ} {C : ℝ} {T : StressInsertion} {χ : RealTest}
    {n m : ℕ} {y : Config 2 n} {z' : Config 2 m} {r t : ℝ}

/-- The joint representation applies on a full neighborhood of time zero. -/
theorem flow_pair (hc : Joint.Coherent (data h p ha W)) (hK : Joint.Represents (data h p ha W) K)
    (hy : FlowGroup y r (inside (1/16))) (hz : FlowGroup z' t (outside 1)) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      ⟪move (Probe.scale h p) s
        (magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
          (magnet h p) (magnet_facts h p ha).2.2.1 y r),
        magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
          (magnet h p) (magnet_facts h p ha).2.2.1 z' t⟫ =
        (Joint.probeScale η p)⁻¹ ^ (n+m) * ((Real.exp (-s) ^ Δ) ^ n *
          magneticKernel K (n+m) (Fin.append (fun i => Real.exp (-s) • y i) z')) := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hm := (magnet_facts h p ha).2.2.1
  filter_upwards [flow_moving_apart hy hz] with s hsep
  have hpos (i : Fin (n+m)) :
      0 < Fin.append (fun _ : Fin n => Real.exp (-s) * r) (fun _ : Fin m => t) i := by
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using mul_pos (Real.exp_pos (-s)) hy.pos
    | right i => simpa only [Fin.append_right] using hz.pos
  rw [move_magneticProduct hμ (Probe.scale h p) hm y s hy.pos, real_inner_smul_left,
    mul_left_comm ((Joint.probeScale η p)⁻¹ ^ (n+m))]
  apply congrArg ((Real.exp (-s) ^ Δ) ^ n * ·)
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact (integral_congr_ae (flow_product_ae hμ (Probe.scale h p) hm
    (fun i => Real.exp (-s) • y i) z' (Real.exp (-s) * r) t)).trans
      (magnet_moment h p ha hc hK _ _ hpos hsep)

/-- Radial time gives the same charge as a compactly supported dilation
which moves exactly the inner magnetic points. -/
theorem flow_slope (hc : Joint.Coherent (data h p ha W))
    (hT : IsStressEnergyTensor ν z η Δ ℓ T C) (hK : Joint.Represents (data h p ha W) T.kernel)
    (hχ : Cutoff χ) (hy : FlowGroup y r (inside (1/16))) (hz : FlowGroup z' t (outside 1)) :
    slope (Probe.scale h p) (Real.log 16)
      (magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        (magnet h p) (magnet_facts h p ha).2.2.1 y r)
      (magneticProduct ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        (magnet h p) (magnet_facts h p ha).2.2.1 z' t) =
      (Joint.probeScale η p)⁻¹ ^ (n+m) *
        WardCharge.charge (k := 0) T.kernel Fin.elim0 (Fin.append y z') Fin.elim0 χ 0 := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hm := (magnet_facts h p ha).2.2.1
  have hF := magneticProduct_local hμ (Probe.scale h p) hm hy.pos hy.local_ball
  have hG := magneticProduct_local hμ (Probe.scale h p) hm hz.pos hz.local_ball
  have he : Real.exp (-Real.log 16) = 1/16 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [← he] at hF
  have hd := move_slope hμ (Probe.conformal h p) (Real.log_pos (by norm_num : (1 : ℝ) < 16)) hF hG
  have hw := (flow_derivative hT hχ hy.injective hz.injective hy.mem hz.mem).const_mul
    ((Joint.probeScale η p)⁻¹ ^ (n+m))
  apply neg_injective
  rw [← mul_neg]
  exact hd.unique (hw.congr_of_eventuallyEq (flow_pair h p ha hc hK hy hz))

end StressTensor.IsingIII.RadialSpin.Odd
