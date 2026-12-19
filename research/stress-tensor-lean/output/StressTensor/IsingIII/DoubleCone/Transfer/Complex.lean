module

public import StressTensor.IsingIII.DoubleCone.Transfer.Graph
public import StressTensor.IsingIII.FieldIdentity.ComplexGraph
public import StressTensor.IsingIII.RealTime.Joint.Window

/-! Real and imaginary parts on one common magnetic word core.
The complex window is summed on the joint domain before taking closure. -/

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

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open QFTInfra.WightmanAxiom (JointField IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (stressLabel)
open scoped SchwartzMap

variable {F : ComplexWindow}

def complexTest (A B : TensorTest O) : ComplexWindow :=
  fun k => complexify (A.val k) + Complex.I • complexify (B.val k)

def CompactWindow (O : Set (Point 2)) (F : ComplexWindow) : Prop :=
  ∀ k, HasCompactSupport ⇑(F k) ∧ tsupport ⇑(F k) ⊆ O

theorem complexTest_compact (A B : TensorTest O) : CompactWindow O (complexTest A B) := by
  have hc (A : TensorTest O) (k : Index) : tsupport ⇑(complexify (A.val k)) = tsupport ⇑(A.val k) :=
    StarCore.magnetic_tsupport _
  intro k
  have hs : tsupport ⇑(complexTest A B k) ⊆ tsupport ⇑(A.val k) ∪ tsupport ⇑(B.val k) := by
    rw [← hc A k, ← hc B k]
    refine (tsupport_add ⇑(complexify (A.val k)) (fun x => Complex.I • complexify (B.val k) x)).trans
      (Set.union_subset_union (Set.Subset.refl _) ?_)
    exact tsupport_comp_subset (g := fun y : ℂ => Complex.I • y) (smul_zero _) _
  exact ⟨((A.property k).1.isCompact.union (B.property k).1).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans (Set.union_subset (A.property k).2 (B.property k).2)⟩

theorem CompactWindow.split (hf : CompactWindow O F) :
    ∃ A B : TensorTest O, F = complexTest A B := by
  have hp (L : ℂ →L[ℝ] ℝ) (k : Index) :
      Window.Local O (SchwartzMap.postcompCLM L (F k)) := by
    have hs : tsupport ⇑(SchwartzMap.postcompCLM L (F k)) ⊆ tsupport ⇑(F k) :=
      tsupport_comp_subset (map_zero L) (F k)
    exact ⟨(hf k).1.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (hf k).2⟩
  refine ⟨⟨_, hp Complex.reCLM⟩, ⟨_, hp Complex.imCLM⟩, ?_⟩
  funext k
  apply SchwartzMap.ext
  intro x
  change F k x = ((F k x).re : ℂ) + Complex.I * ((F k x).im : ℂ)
  rw [mul_comm, Complex.re_add_im]

theorem complexTest_apply (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (A B : TensorTest O) {x : GNS.space R} (hx : Smooth R x) :
    (∑ k : Index, D.stress M k.1 k.2 (complexTest A B k) x) =
      D.tensorField M A.val x + Complex.I • D.tensorField M B.val x := by
  rw [D.tensor_apply M _ hx, D.tensor_apply M _ hx, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (D.matrix M k.1 k.2).field (complexify (A.val k) + Complex.I • complexify (B.val k)) x = _
  rw [(D.matrix M k.1 k.2).test_add _ _ hx, (D.matrix M k.1 k.2).test_smul _ _ hx]
  rfl

theorem Transfer.complex_graph (S : Transfer D M O P) (A B : TensorTest O) :
    Graph.Transport S.U ((D.joint M).smearTensor stressLabel (complexTest A B)).closure.graph
      ((D.joint M).smearTensor stressLabel (complexTest (S.tensor A) (S.tensor B))).closure.graph := by
  refine S.transport (Y := fun s => ∑ k : Index,
      D.stress M k.1 k.2 (complexTest A B k) (GNS.vector R s))
    (Z := fun s => ∑ k : Index,
      D.stress M k.1 k.2 (complexTest (S.tensor A) (S.tensor B) k) (GNS.vector R s))
    (complex_word_graph D M _ S.openSource S.source) (complex_word_graph D M _ S.openTarget S.target) ?_
  intro s hs
  have hx : Smooth R (GNS.vector R s) := GNS.vector_smooth R Diamond.time _
  have hy : Smooth R (GNS.vector R (s.map (Window.relabel S.scalar))) :=
    GNS.vector_smooth R Diamond.time _
  rw [complexTest_apply D M _ _ hx, complexTest_apply D M _ _ hy, map_add, map_smul,
    S.stress _ _ hs, S.stress _ _ hs, S.words _ hs]

#check @complexTest_compact
#print axioms complexTest_compact
#check @CompactWindow.split
#print axioms CompactWindow.split
#check @complexTest_apply
#print axioms complexTest_apply
#check @Transfer.complex_graph
#print axioms Transfer.complex_graph

end StressTensor.IsingIII.DoubleCone
end
