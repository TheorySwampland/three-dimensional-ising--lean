module

public import StressTensor.IsingIII.DoubleCone.Closure
public import StressTensor.IsingIII.RealTime.Boundary.Wedge

/-! From the original magnetic right wedge to the original double cone. -/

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

theorem right_region : RealTime.Schur.region 1 0 = wedge := by
  have hm : SpatialRotation.matrix 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [SpatialRotation.matrix, Matrix.one_apply]
  have he (x : Point 2) : RealTime.Schur.motion 1 0 x = x := by
    change (SpatialRotation.matrix 1).mulVec x + 0 = x
    rw [hm, one_mulVec, add_zero]
  have hfun : ⇑(RealTime.Schur.motion 1 0) = id := funext he
  rw [RealTime.Schur.region, hfun, Set.image_id]
  exact Set.ext fun x => Modular.Bisognano.wedge_mem

variable (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

/-- Affiliation with the original right-wedge algebra of the magnetic field. -/
theorem affiliated_right (A : TensorTest wedge) :
    RealTime.Schur.SymmetricGraph.Affiliated
      (SymmetricGraph.graph (D.tensorOp M A.val).closure) (Edge.localAlg R wedge) := by
  have hs : ∀ i, Edge.Supported (RealTime.Schur.region 1 0) (A.val i) := by
    rw [right_region]
    exact A.property
  have he := D.wedge_affiliated M A.val 1 0 hs
  rw [right_region] at he
  exact he

/-- Once the two word actions hold, the wedge theorem gives affiliation
in the original double-cone algebra on the entire closed domain. -/
theorem affiliated_cone (hv : ActsOnWords Δ V) (ht : ActsOnStress D M V) (A : TensorTest cone) :
    RealTime.Schur.SymmetricGraph.Affiliated
      (SymmetricGraph.graph (D.tensorOp M A.val).closure) (Edge.localAlg R cone) :=
  ((stress_graph D M hv ht A).affiliated_conjugate
    (hv.original_algebra hσ)).mpr (affiliated_right D M (tensorEquiv A))

theorem commutant_cone (hv : ActsOnWords Δ V) (ht : ActsOnStress D M V) (A : TensorTest cone) :
    ∀ B ∈ (Edge.localAlg R cone).commutant, ∀ ξ : (D.tensorOp M A.val).closure.domain,
      ∃ hx : B ξ.val ∈ (D.tensorOp M A.val).closure.domain,
        (D.tensorOp M A.val).closure ⟨B ξ.val, hx⟩ = B ((D.tensorOp M A.val).closure ξ) :=
  (stress_graph D M hv ht A).pullback (hv.original_algebra hσ) (affiliated_right D M (tensorEquiv A))

#check @right_region
#print axioms right_region
#check @affiliated_right
#print axioms affiliated_right
#check @affiliated_cone
#print axioms affiliated_cone
#check @commutant_cone
#print axioms commutant_cone

end StressTensor.IsingIII.DoubleCone
end
