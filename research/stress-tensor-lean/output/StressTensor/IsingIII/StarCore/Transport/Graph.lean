module

public import StressTensor.IsingIII.StarCore.Standard
public import StressTensor.IsingIII.StarCore.Transport.Main

/-! Functoriality of simultaneous closure under a local change of tests.
Only the forward image of each magnetic word is needed for an inclusion.
Equality of the original algebras gives equality of both Tomita graphs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Modular (standard localSpace localSpace_covariant mem_mulI_iff)
open UniqueCFT.Modular.Inclusion (StandardAt)

variable {R : WightmanFamily 2} {O P : Set (Point 2)} {x y : GNS.space R}

/-- Carry the graph core into a larger region using only the magnetic words.
This statement imposes no covariance condition on any additional field. -/
theorem pairClosure_map (V : Motion (GNS.space R))
    (hu : ∀ u, FieldIdentity.LocalWord O u → ∃ v, FieldIdentity.LocalWord P v ∧
      V (GNS.vector R u) = GNS.vector R v ∧
      V (GNS.vector R u.reverse) = GNS.vector R v.reverse)
    (hp : (x,y) ∈ (pairSpan R O).topologicalClosure) :
    (V x,V y) ∈ (pairSpan R P).topologicalClosure := by
  refine pairClosure_pullback V.symm ?_ hp
  intro u h
  obtain ⟨v,hv,he,hr⟩ := hu u h
  refine ⟨v,hv,?_,?_⟩
  · rw [← he, V.symm_apply_apply]
  · rw [← hr, V.symm_apply_apply]

theorem graph_of_word_map (ho : HasPairCore R O)
    (hs : StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (ht : StandardAt (Edge.localAlg R P) (GNS.vacuum R))
    (V : Motion (GNS.space R))
    (hu : ∀ u, FieldIdentity.LocalWord O u → ∃ v, FieldIdentity.LocalWord P v ∧
      V (GNS.vector R u) = GNS.vector R v ∧
      V (GNS.vector R u.reverse) = GNS.vector R v.reverse)
    (hg : Modular.Graph (standard hs.1 hs.2) x y) :
    Modular.Graph (standard ht.1 ht.2) (V x) (V y) :=
  graph_of_pair ht (pairClosure_map V hu ((ho.graph_iff hs).mpr hg))

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω x y : E} {U : Motion E}

theorem graph_conjugate (hs : StandardAt M Ω) (ht : StandardAt N Ω)
    (hΩ : U Ω = Ω) (he : conjugate U M = N) :
    Modular.Graph (standard hs.1 hs.2) x y ↔
      Modular.Graph (standard ht.1 ht.2) (U x) (U y) := by
  have hh (z) : z ∈ localSpace M Ω ↔ U z ∈ localSpace N Ω := by
    rw [localSpace_covariant U M Ω z, hΩ, he]
  have hi (z) : z ∈ (localSpace M Ω).mulI ↔ U z ∈ (localSpace N Ω).mulI := by
    rw [mem_mulI_iff, mem_mulI_iff]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_, (hh _).mp hv, map_smul _ _ _⟩
    · rintro ⟨v,hv,hz⟩
      obtain ⟨w,rfl⟩ := U.surjective v
      exact ⟨w, (hh _).mpr hv, U.injective (hz.trans (map_smul _ _ _).symm)⟩
  change (x+y ∈ localSpace M Ω ∧ x-y ∈ (localSpace M Ω).mulI) ↔
    U x+U y ∈ localSpace N Ω ∧ U x-U y ∈ (localSpace N Ω).mulI
  rw [hh, hi, map_add, map_sub]

theorem adjoint_graph_conjugate (hs : StandardAt M Ω) (ht : StandardAt N Ω)
    (hΩ : U Ω = Ω) (he : conjugate U M = N) :
    Modular.Graph (standard hs.1 hs.2).symplComp x y ↔
      Modular.Graph (standard ht.1 ht.2).symplComp (U x) (U y) := by
  have hc : StandardAt M.commutant Ω :=
    ⟨hs.2, by rw [VonNeumannAlgebra.commutant_commutant]; exact hs.1⟩
  have hd : StandardAt N.commutant Ω :=
    ⟨ht.2, by rw [VonNeumannAlgebra.commutant_commutant]; exact ht.1⟩
  rw [← Modular.standard_commutant hs.1 hs.2 hc.2, ← Modular.standard_commutant ht.1 ht.2 hd.2]
  exact graph_conjugate hc hd hΩ (by rw [← conjugate_commutant, he])

end

end StressTensor.IsingIII.StarCore
end
