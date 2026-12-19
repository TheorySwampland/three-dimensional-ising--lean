module

public import StressTensor.IsingIII.StarCore.Joint
public import StressTensor.IsingIII.StarCore.Motion.Geometry
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import StressTensor.IsingIII.FieldIdentity.Cyclic.Main
import UniqueCFT.Conformal.Spectrum.Actual

/-! The Tomita graph of the original local magnetic algebra. Cyclicity
on the complementary side follows from containment in a physical wedge.
No identification of a double cone's commutant with a geometric region
is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {O : Set (Point 2)} {x y v : GNS.space R}

/-- Every nonempty bounded open region is standard at the magnetic vacuum. -/
theorem bounded_standard (h : IsMagneticCFTLimit ν z μ R Δ)
    (ho : IsOpen O) (hn : O.Nonempty) (hb : Bornology.IsBounded O) :
    Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R) := by
  refine ⟨Modular.Bisognano.cyclic_localAlg (Wick.actualPair h.2.1.reconstruction) ho hn, ?_⟩
  obtain ⟨e,b,hs⟩ := FieldIdentity.wedge_contains hb.isCompact_closure
  have hi := Edge.localAlg_mono R (subset_closure.trans hs)
  intro ξ
  refine closure_mono ?_ (FieldIdentity.wedge_cyclic h e b ξ)
  rintro _ ⟨B,hB,rfl⟩
  have hc : B ∈ (Edge.localAlg R O).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hB A (hi hA)
  exact ⟨⟨B,hc⟩, rfl⟩

theorem cone_standard (h : IsMagneticCFTLimit ν z μ R Δ) (hO : ConeImage O) :
    Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R) :=
  bounded_standard h hO.open_nonempty.1 hO.open_nonempty.2 hO.isBounded

/-- Any bounded local operator admits the same paired approximation. -/
theorem HasPairCore.bounded_pair (ho : HasPairCore R O)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ Edge.localAlg R O) :
    (A (GNS.vacuum R), star A (GNS.vacuum R)) ∈ (pairSpan R O).topologicalClosure := by
  apply ho
  intro B hB hs
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hB A hA]

theorem graph_of_pair (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (hp : (x,y) ∈ (pairSpan R O).topologicalClosure) :
    Modular.Graph (Modular.standard hs.1 hs.2) x y := by
  apply Diamond.graph_of_local_pair hs.1 hs.2
  intro B hB hb
  rw [pair_commutant_star hp B hB, hb.star_eq]

/-- The simultaneous magnetic closure is precisely the Tomita graph. -/
theorem HasPairCore.graph_iff (ho : HasPairCore R O)
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R)) :
    (x,y) ∈ (pairSpan R O).topologicalClosure ↔
      Modular.Graph (Modular.standard hs.1 hs.2) x y := by
  refine ⟨graph_of_pair hs, fun hg => ?_⟩
  obtain ⟨A,hA,hx,hy⟩ := Modular.graph_approx hs.1 hs.2 hg
  exact (pairSpan R O).isClosed_topologicalClosure.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall fun n => ho.bounded_pair (hA n))

/-- The second limit is uniquely determined by the first. -/
theorem pair_unique (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (hp : (x,y) ∈ (pairSpan R O).topologicalClosure)
    (hq : (x,v) ∈ (pairSpan R O).topologicalClosure) : y = v :=
  (graph_of_pair hs hp).unique (graph_of_pair hs hq)

end StressTensor.IsingIII.StarCore
end
