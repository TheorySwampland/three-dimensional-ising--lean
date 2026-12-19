module

public import StressTensor.IsingIII.DoubleCone.Prefix.Magnetic
public import StressTensor.IsingIII.DoubleCone.Closure
import StressTensor

/-! The point unitary transports the magnetic words, their closed graphs
and the original local algebras. Its definition only uses the magnetic witness. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

theorem Vh_words : ActsOnWords Δ (Vh hσ) := by
  obtain ⟨ℓ,⟨hd,hf,T,C,_,hT⟩,_⟩ := StressTensor.lattice_realization hσ
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hmesh : IsVanishingMesh a := ⟨ha,ht⟩
  exact Prefix.magnetic_words (RealTime.source hσ p hmesh) (RealTime.Unit.model hσ p)
    ⟨hd,hf⟩ hT

theorem Vh_magnetic {f : RealTest} (hf : Window.Local cone f) :
    Graph.Transport (Vh hσ) (Magnetic.graph R f) (Magnetic.graph R (magneticPush Δ f)) :=
  (Vh_words hσ).original_graph hσ hf

theorem Vh_algebra :
    conjugate (Vh hσ) (Edge.localAlg R cone) = Edge.localAlg R wedge :=
  (Vh_words hσ).original_algebra hσ

theorem Vh_local :
    conjugate (Vh hσ) (Edge.localAlg R cone) = Modular.Bisognano.right R :=
  (Vh_algebra hσ).trans (wedge_eq_right R)

theorem Vh_parity (Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hΓ : ∀ v, Γ (GNS.vector R v) = (-1 : ℂ) ^ v.length • GNS.vector R v)
    (x : GNS.space R) : Vh hσ (Γ x) = Γ (Vh hσ x) := by
  have he : (Γ.trans (Vh hσ)).toContinuousLinearEquiv.toContinuousLinearMap =
      ((Vh hσ).trans Γ).toContinuousLinearEquiv.toContinuousLinearMap := by
    have hd := polynomial_dense hσ.2.1.reconstruction isOpen_cone ⟨0,zero_mem_cone⟩
    unfold polynomial at hd
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨v,hv,rfl⟩
    change Vh hσ (Γ (GNS.vector R v)) = Γ (Vh hσ (GNS.vector R v))
    rw [hΓ, map_smul, Vh_words hσ v hv, hΓ, List.length_map]
  exact DFunLike.congr_fun he x

#check @Vh_words
#print axioms Vh_words
#check @Vh_magnetic
#print axioms Vh_magnetic
#check @Vh_algebra
#print axioms Vh_algebra
#check @Vh_local
#print axioms Vh_local
#check @Vh_parity
#print axioms Vh_parity

end StressTensor.IsingIII.DoubleCone
end
