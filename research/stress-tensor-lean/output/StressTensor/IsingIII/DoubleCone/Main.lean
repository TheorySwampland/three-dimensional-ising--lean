module

public import StressTensor.IsingIII.DoubleCone.Affine.Interval

/-! All chronological double cones of the original magnetic net. The
same unitary witnesses the two graph changes and commutes with spin reversal. -/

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

open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous openFutureCone)
open QFTInfra.WightmanAxiom (JointField IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (stressLabel doubleCone LocallyAffiliated TensorAffiliation)
variable {O P : Set (Point 2)} {u v : Point 2}

include hℓ hT

/-- Complex tensor tests, including arbitrary cancellations between the
nine entries, are summed before graph closure. -/
theorem window_affiliation (huv : v - u ∈ openFutureCone 2) :
    WindowAffiliation D M (doubleCone u v) := by
  obtain ⟨S⟩ := interval_right D M hℓ hT huv
  exact S.pull_affiliation (wedge_affiliation D M)

/-- Every compactly supported complex component of the actual stress. -/
theorem locally_affiliated :
    LocallyAffiliated (D.joint M) stressLabel (Edge.localAlg R) :=
  fun _ _ huv => (window_affiliation D M hℓ hT huv).component

/-- The real nine-entry window as a single operator on the joint domain. -/
theorem tensor_affiliation : TensorAffiliation (D.joint M) (Edge.localAlg R) := by
  intro u v huv f hf
  have he := (window_affiliation D M hℓ hT huv).real ⟨f,hf⟩
  rw [← D.smear_real] at he
  exact he

/-- The unitary and both test bijections are chosen once for the two
regions. They work for all compact tests and every magnetic grading. -/
theorem interval_wedge_graph (huv : v - u ∈ openFutureCone 2)
    (L : Tensor) (hL : IsProperOrthochronous L) (b : Point 2) :
    let W := (fun x => L.mulVec x + b) '' wedge
    ∃ (U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
      (e : Window.Test (doubleCone u v) ≃ Window.Test W)
      (d : TensorTest (doubleCone u v) ≃ TensorTest W),
      U (GNS.vacuum R) = GNS.vacuum R ∧
      conjugate U (Edge.localAlg R (doubleCone u v)) = Edge.localAlg R W ∧
      (∀ f : Window.Test (doubleCone u v), Graph.Transport U (Magnetic.graph R f.val) (Magnetic.graph R (e f).val)) ∧
      (∀ A : TensorTest (doubleCone u v), Graph.Transport U (D.tensorOp M A.val).closure.graph
        (D.tensorOp M (d A).val).closure.graph) ∧
      ∀ Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R,
        (∀ s, Γ (GNS.vector R s) = (-1 : ℂ) ^ s.length • GNS.vector R s) →
        ∀ x, U (Γ x) = Γ (U x) := by
  obtain ⟨S⟩ := interval_wedge D M hℓ hT huv L hL b
  exact ⟨S.U,S.scalar,S.tensor,S.vacuum,S.algebra,S.magnetic_graph,S.tensor_graph,S.parity⟩

#check @window_affiliation
#print axioms window_affiliation
#check @locally_affiliated
#print axioms locally_affiliated
#check @tensor_affiliation
#print axioms tensor_affiliation
#check @interval_wedge_graph
#print axioms interval_wedge_graph

end StressTensor.IsingIII.DoubleCone
end
