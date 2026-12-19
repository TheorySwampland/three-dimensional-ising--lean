module

public import StressTensor.IsingIII.RadialSpin.Proportional
import StressTensor.Native.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response
import StressTensor.Construction.Displacement
import StressTensor.Lower.Main

/-! Existence and multiplicity one for the even spin-two multiplet at
radial energy three, on the magnetic sphere of each prescribed probe. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}

/-- Project the unit window on the given sphere. Its shear entry is
detected by the separated translation experiment in the original units. -/
theorem exists_nonzero_multiplet (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) :
    ∃ W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W := by
  obtain ⟨Q, hQ⟩ := Native.probe_unit_pair h p ha (Native.Rational.Limit.mirrors h)
  obtain ⟨_, _, hc⟩ := Affine.centered_experiment h
  have hs := hc.separated h
  have hw : Construction.Displacement ν z Δ := Ward.displacement h
  have hcf := Probe.conformal h p
  have hd := Lower.direction hcf Q h hQ (hc.similarity h)
    (Lower.Radial.experiment_regular hs) (hw.separated h hs)
  let P := Q.point hcf
  refine ⟨P.W, ?_, P.W_symmetric, Q.point_traceless hcf, P.W_even, P.W_mirror, P.W_mode hcf⟩
  intro hz
  exact hd.nonzero (DFunLike.congr_fun hz Native.face)

/-- Every even, symmetric traceless, reflection-covariant tensor at
energy three is a unique real multiple of a nonzero such tensor. -/
theorem exists_unique_multiplet_line (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) :
    ∃ W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W ∧
      ∀ U : Tensor →ₗ[ℝ] Space (Probe.law η p),
        Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) U →
        ∃! c : ℝ, U = c • W := by
  obtain ⟨W, hn, hW⟩ := exists_nonzero_multiplet h p ha
  exact ⟨W, hn, hW, fun _ hU => proportional h p ha hW hn hU⟩

end StressTensor.IsingIII.RadialSpin
