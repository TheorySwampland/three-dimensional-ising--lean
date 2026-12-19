module

public import StressTensor.IsingIII.RadialSpin.Odd.Strain.Linear
public import StressTensor.IsingIII.RadialSpin.Odd.Reading.Main
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Algebra
import StressTensor.IsingIII.WardCharge.Integral

/-! Identification of the radial dilation integral with the dilation
charge of a separated kernel. The stress center is only tested where
the strain is supported. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open DilationCharge (strainWindow integrand)
open WardCharge (charge integrand_zero)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    {χ : RealTest} {s : ℝ} {n : ℕ} {F G : Ambient (Probe.law η p)}

private theorem singleton_cons {E : Type*} (x : E) :
    (Fin.cons x Fin.elim0 : Fin 1 → E) = ![x] := by
  funext i
  rw [show i = 0 by omega]
  rfl

/-- The two background records may split the magnetic slots arbitrarily.
Only their product enters the charge, with one change of unit per slot. -/
theorem dilation_charge_of_product
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hK : Joint.Represents (data h p ha W) K)
    (hχ : HasCompactSupport (χ : Point 2 → ℝ)) (y : Config 2 n) (ρ : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hd : ∀ i j, i ≠ j → 4 * (ρ i + ρ j) < radius (y i - y j))
    (hs : 0 < s) (hw : ∀ x ∈ tsupport (strainWindow χ 0),
      ∀ i, 4 * (s + ρ i) < radius (x - y i))
    (hfg : ∀ᵐ ω ∂(Probe.law η p).toMeasure, F ω * G ω =
      ∏ i, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        Δ (magnet h p) (y i) (ρ i) ω) :
    dilation ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      (entries W) s χ F G =
        (Joint.probeScale η p)⁻¹ ^ n * charge (k := 0) K Fin.elim0 y Fin.elim0 χ 0 := by
  rw [dilation_strain hW hχ, charge, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hb := insert_bounded ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
    (hW.mode (strainWindow χ 0 x)) x s
  by_cases hx : x ∈ tsupport (strainWindow χ 0)
  · rw [bind_integral hb, integrand, singleton_cons, singleton_cons,
      ← stress_magnet_moment h p ha hW hc hK y ρ hρ hd x s hs (hw x hx)]
    apply integral_congr_ae
    filter_upwards [hfg] with ω he
    rw [mul_assoc, he]
  · have he := bind_smul_left hb 0 F G
    rw [zero_smul, zero_mul] at he
    rw [integrand_zero K _ _ _ hx, mul_zero, image_eq_zero_of_notMem_tsupport hx, map_zero,
      insertAt, Submodule.coe_zero, map_zero, smul_zero, he]

end StressTensor.IsingIII.RadialSpin.Odd
