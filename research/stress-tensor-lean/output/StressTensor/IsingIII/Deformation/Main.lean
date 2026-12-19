module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Definition
public import StressTensor.IsingIII.Deformation.Basic
import StressTensor.IsingIII.Deformation.Array
import StressTensor.IsingIII.Deformation.Pull

/-! Local singularity for a finite change of coordinates. The observation
space uses only tests supported in the chosen neighborhood, so no growth
bound on the diffeomorphism or the multiplier at infinity is needed. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation (Test)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {F : Change} {p e : Point 2} {U : Set (Point 2)}

/-- A single direction with uncompensated stretch suffices. -/
theorem singular_of_direction (h : IsMagneticCFTLimit ν z μ R Δ) (he : radius e = 1)
    (hne : F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ) ≠ 1)
    (hU : U ∈ 𝓝 p) (pull : Test U → RealTest) (hpull : ∀ t, F.Pulls t.val (pull t)) :
    (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) := by
  obtain ⟨P⟩ := profile_of_direction h he hne
  exact P.singular h hU pull hpull

/-- The conclusion holds for every implementation of the test pullback. -/
theorem singular_of_anisotropic (h : IsMagneticCFTLimit ν z μ R Δ)
    (hd : F.Anisotropic p) (hU : U ∈ 𝓝 p)
    (pull : Test U → RealTest) (hpull : ∀ t, F.Pulls t.val (pull t)) :
    (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) := by
  obtain ⟨P⟩ := profile_of_anisotropic h hd
  exact P.singular h hU pull hpull

end StressTensor.IsingIII.Deformation

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.Deformation
open scoped Topology ContDiff

/-- Unequal stretches at p distinguish the two laws on every
neighborhood, even with an arbitrary smooth positive multiplier. -/
theorem mutually_singular_deformation (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (φ : Point 2 ≃ₜ Point 2) (hφ : ContDiff ℝ ∞ φ) (hi : ContDiff ℝ ∞ φ.symm)
    (a : Point 2 → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ x, 0 < a x) (p : Point 2)
    (hd : ∃ e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
      radius (fderiv ℝ φ p e) ≠ radius (fderiv ℝ φ p f))
    (U : Set (Point 2)) (hU : U ∈ 𝓝 p) :
    ∃ pull : Test U → RealTest,
      (∀ t y, pull t y = a (φ.symm y) * |(fderiv ℝ φ.symm y).det| * t.val (φ.symm y)) ∧
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
        (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) := by
  let F : Change := ⟨φ,a,hφ,hi,ha,ha_pos⟩
  choose pull hpull using fun t : Test U => F.exists_pull t.property.1
  exact ⟨pull,hpull,singular_of_anisotropic h (F := F) hd hU pull hpull⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation
