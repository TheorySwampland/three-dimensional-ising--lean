module

public import UniqueCFT.Conformal.Spectrum.Net

/-! The original magnetic field graph in ordinary product coordinates.
This changes the model of the product without changing the GNS space
or the domain used to close the field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Magnetic

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D

variable (R : WightmanFamily 2) (f : RealTest)

/-- The closed letter graph, expressed in the product type of operator graphs. -/
def graph : Submodule ℂ (GNS.space R × GNS.space R) :=
  (Edge.graph R f).comap
    (WithLp.prodContinuousLinearEquiv 2 ℂ (GNS.space R) (GNS.space R)).symm.toLinearEquiv.toLinearMap

theorem mem_graph (x y : GNS.space R) :
    (x,y) ∈ graph R f ↔ Double.pair x y ∈ Edge.graph R f := Iff.rfl

theorem graph_closed : IsClosed (graph R f : Set (GNS.space R × GNS.space R)) :=
  (Edge.graph_closed R f).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ (GNS.space R) (GNS.space R)).symm.continuous

theorem letter_mem (u : List RealTest) :
    (GNS.vector R u, GNS.vector R (f :: u)) ∈ graph R f :=
  Edge.letter_mem R f u

/-- The generating pairs use all original real words. -/
theorem graph_eq :
    graph R f = (Submodule.span ℂ (Set.range fun u : List RealTest =>
      (GNS.vector R u, GNS.vector R (f :: u)))).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range fun u : List RealTest =>
    (GNS.vector R u, GNS.vector R (f :: u)))
  let W := WithLp.prodContinuousLinearEquiv 2 ℂ (GNS.space R) (GNS.space R)
  apply le_antisymm
  · intro z hz
    refine Edge.graph_induction R (f := f) (P := fun v => W v ∈ S.topologicalClosure)
      ((Submodule.isClosed_topologicalClosure S).preimage W.continuous)
      (fun u => S.le_topologicalClosure (Submodule.subset_span ⟨u, rfl⟩))
      ?_ ?_ ?_ (v := W.symm z) hz
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  · refine (graph_closed R f).closure_subset_iff.mpr ?_
    change S ≤ graph R f
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact letter_mem R f u

end StressTensor.IsingIII.DoubleCone.Magnetic
end
