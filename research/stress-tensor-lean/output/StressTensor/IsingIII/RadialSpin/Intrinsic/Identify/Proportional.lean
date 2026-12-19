module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Identify.Pair
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Assembly.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Equivalence

/-! Both parts of a conserved complex tensor lie on the same real stress
line. This fixes a single complex coefficient, without any calibration. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)}

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

theorem complex_proportional (hW : Multiplet limitLaw scaleLaw W) (hne : W ≠ 0)
    (w : Fin 3 → Fin 3 → Sphere (Probe.law η p))
    (hr : ConservedTensor limitLaw scaleLaw (assemble (fun i j => re (w i j))))
    (hi : ConservedTensor limitLaw scaleLaw (assemble (fun i j => im (w i j)))) :
    ∃! c : ℂ, ∀ i j, w i j = c • embed (W (Matrix.single i j 1)) := by
  have hparts (u : Fin 3 → Fin 3 → Space (Probe.law η p))
      (hu : ConservedTensor limitLaw scaleLaw (assemble u)) :
      ∃ c : ℝ, ∀ i j, u i j = c • W (Matrix.single i j 1) := by
    obtain ⟨c, he, _⟩ := proportional h p ha hW hne ((conserved_iff_multiplet h p ha).mp hu)
    refine ⟨c, fun i j => ?_⟩
    rw [← assemble_single u i j, he, LinearMap.smul_apply]
  obtain ⟨a, ha'⟩ := hparts (fun i j => re (w i j)) hr
  obtain ⟨b, hb⟩ := hparts (fun i j => im (w i j)) hi
  exact complex_of_parts (W := W) (w := w) (a := a) (b := b) (hW.face_ne_zero hne) ha' hb

end StressTensor.IsingIII.RadialSpin.Intrinsic
