module

public import StressTensor.IsingIII.DoubleCone.Prefix.Insertion
public import StressTensor.IsingIII.DoubleCone.Local
public import StressTensor.IsingIII.DoubleCone.Affiliation

/-! One and the same unitary implements every magnetic graph and the
entire nine-entry tensor sum. The transport is two-sided on closed graphs. -/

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

theorem tensorEquiv_sum (A : TensorTest cone) (w : Index) :
    (tensorEquiv A).val w =
      ∑ v : Index, (Prefix.entry ⟨_,A.property v⟩ v w).val := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem stress_sum {x : GNS.space R} (hx : Smooth R x)
    (w : Index) (f : Index → RealTest) :
    D.stress M w.1 w.2 (complexify (∑ v, f v)) x =
      ∑ v, D.stress M w.1 w.2 (complexify (f v)) x := by
  rw [map_sum]
  exact map_sum ((D.matrix M w.1 w.2).test hx) (fun v => complexify (f v)) Finset.univ

include hℓ hT

theorem Vh_stress : ActsOnStress D M (Vh hσ) := by
  intro A s hs
  have hx : Smooth R (GNS.vector R s) := GNS.vector_smooth R Diamond.time s
  have hy : Smooth R (GNS.vector R (s.map (magneticPush Δ))) :=
    GNS.vector_smooth R Diamond.time _
  rw [D.tensor_apply M _ hx, D.tensor_apply M _ hy, map_sum]
  have he (v : Index) := Prefix.entry_vector D M hℓ hT ⟨_,A.property v⟩ v hs
  change (∑ v : Index, Vh hσ (D.stress M v.1 v.2 (complexify (A.val v)) (GNS.vector R s))) =
    ∑ w : Index, D.stress M w.1 w.2 (complexify ((tensorEquiv A).val w))
      (GNS.vector R (s.map (magneticPush Δ)))
  simp only [he, tensorEquiv_sum, stress_sum D M hy]
  rw [Finset.sum_comm]

theorem Vh_tensor_graph (A : TensorTest cone) :
    Graph.Transport (Vh hσ) (D.tensorOp M A.val).closure.graph
      (D.tensorOp M (tensorEquiv A).val).closure.graph :=
  stress_graph D M (Vh_words hσ) (Vh_stress D M hℓ hT) A

theorem Vh_tensor_inverse (B : TensorTest wedge) :
    Graph.Transport (Vh hσ).symm (D.tensorOp M B.val).closure.graph
      (D.tensorOp M (tensorEquiv.symm B).val).closure.graph := by
  have he := (Vh_tensor_graph D M hℓ hT (tensorEquiv.symm B)).symm
  rwa [Equiv.apply_symm_apply] at he

theorem Vh_tensor_affiliated (A : TensorTest cone) :
    SymmetricGraph.Affiliated (SymmetricGraph.graph (D.tensorOp M A.val).closure)
      (Edge.localAlg R cone) :=
  affiliated_cone D M (Vh_words hσ) (Vh_stress D M hℓ hT) A

#check @tensorEquiv_sum
#print axioms tensorEquiv_sum
#check @Vh_stress
#print axioms Vh_stress
#check @Vh_tensor_graph
#print axioms Vh_tensor_graph
#check @Vh_tensor_inverse
#print axioms Vh_tensor_inverse
#check @Vh_tensor_affiliated
#print axioms Vh_tensor_affiliated

end StressTensor.IsingIII.DoubleCone
end
