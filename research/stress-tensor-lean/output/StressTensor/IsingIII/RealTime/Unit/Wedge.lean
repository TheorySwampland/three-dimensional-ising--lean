module

public import StressTensor.IsingIII.RealTime.Unit.Local
public import UniqueCFT.Conformal.Modular.Bisognano.Ground
public import UniqueCFT.Conformal.Spectrum.RotationAction
public import UniqueCFT.Entropy.Planar.Equivalence

/-! The local generation, strong locality and wedge duality of the
original magnetic graph net. All three follow from the actual scaling
limit in variance units and the unitary on unscaled words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Unit

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Planar
open UniqueCFT.Modular.Bisognano UniqueCFT.Geometry
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {z : ℝ → NormalizationFactor} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {N : VonNeumannAlgebra (GNS.space R)} {O V : Set (Point 2)}

namespace Model

variable (M : Model μ R p) (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem pull_localAlg (O : Set (Point 2)) :
    represent M.J.symm (Edge.localAlg M.S O) = Edge.localAlg R O := by
  apply VonNeumannAlgebra.ext
  exact fun A => M.localAlg_iff A

theorem push_localAlg (O : Set (Point 2)) :
    represent M.J (Edge.localAlg R O) = Edge.localAlg M.S O := by
  rw [← M.pull_localAlg O]
  exact represent_symm M.J.symm _

include M hμ

theorem generate (h : ∀ x ∈ O, ∃ V, IsOpen V ∧ x ∈ V ∧ Edge.localAlg R V ≤ N) :
    Edge.localAlg R O ≤ N := by
  rw [← M.pull_localAlg, represent_le]
  apply Edge.localAlg_generate (Wick.essentialFields hμ M.reconstruction)
  intro x hx
  obtain ⟨V,ho,hv,hle⟩ := h x hx
  exact ⟨V,ho,hv,(M.push_localAlg V).symm.le.trans (represent_mono M.J hle)⟩

theorem strong_locality (hs : ∀ f, Edge.Supported O f →
    ∀ g, Edge.Supported V g → Edge.Separated f g) :
    Edge.localAlg R O ≤ (Edge.localAlg R V).commutant := by
  rw [← M.pull_localAlg O, ← M.pull_localAlg V, represent_commutant]
  exact represent_mono M.J.symm (Edge.strong_locality (Wick.regularFields hμ M.reconstruction) hs)

theorem wedge_duality : (right R).commutant = left R := by
  unfold right left magnetic
  rw [← M.pull_localAlg, ← M.pull_localAlg (Diamond.nullFrame ⁻¹' Wedge.opposite 0),
    represent_commutant]
  exact congrArg (represent M.J.symm) (magnetic_wedge_duality hμ M.reconstruction)

end Model

variable (h : IsMagneticCFTLimit ν z μ R Δ)

include h

theorem wedge_duality : (right R).commutant = left R := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact (model h p).wedge_duality
    ((Probe.full h p).isSubsequentialScalingLimit (a := a) ⟨ha,ht⟩)

/-- Rotate and translate *both* regions by the same physical motion. -/
theorem moved_wedge_duality (e : Circle) (b : Point 2) :
    let g := fun x => SpatialRotation.physical e x + b
    (Edge.localAlg R (g '' (Diamond.nullFrame ⁻¹' Wedge.region 0))).commutant =
      Edge.localAlg R (g '' (Diamond.nullFrame ⁻¹' Wedge.opposite 0)) := by
  have hm (U : Set (Point 2)) :
      Wedge.conjugate (GNS.translationUnitary R b * SpatialRotation.unitary R e)
        (Edge.localAlg R U) = Edge.localAlg R ((fun x => SpatialRotation.physical e x + b) '' U) := by
    rw [Wedge.conjugate_mul, SpatialRotation.physical_image, Edge.localAlg_translation,
      Set.image_image]
  dsimp only
  rw [← hm, ← hm, Wedge.conjugate_commutant]
  exact congrArg (Wedge.conjugate _) (wedge_duality h)

end StressTensor.IsingIII.RealTime.Unit
end
