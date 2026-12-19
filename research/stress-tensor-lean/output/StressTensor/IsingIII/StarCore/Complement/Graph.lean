module

public import StressTensor.IsingIII.StarCore.Standard

/-! The adjoint Tomita graph is tested by the original magnetic words.
A product in the commutant only needs a common-domain adjoint action
in each slot. No geometric assumption on the commutant enters here. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace

variable {Label : Type*} {R : WightmanFamily 2} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)}
variable {x y v q : GNS.space R}

theorem commutant_graph_of_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x y : E} (hs : Modular.Inclusion.StandardAt M Ω)
    (hw : ∀ B ∈ M, IsSelfAdjoint B → ⟪B Ω, x⟫_ℂ = ⟪y, B Ω⟫_ℂ) :
    Modular.Graph (Modular.standard hs.1 hs.2).symplComp x y := by
  have hh : Modular.Cyclic M.commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hs.1
  rw [← Modular.standard_commutant hs.1 hs.2 hh]
  apply Diamond.graph_of_local_pair hs.2 hh
  rwa [VonNeumannAlgebra.commutant_commutant]

/-- Every point of the adjoint graph pairs with the simultaneous closure. -/
theorem adjoint_graph_pair
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (hg : Modular.Graph (Modular.standard hs.1 hs.2).symplComp x y)
    (hp : (v,q) ∈ (pairSpan R O).topologicalClosure) : ⟪y,v⟫_ℂ = ⟪q,x⟫_ℂ := by
  have hh : Modular.Cyclic (Edge.localAlg R O).commutant.commutant (GNS.vacuum R) := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hs.1
  rw [← Modular.standard_commutant hs.1 hs.2 hh] at hg
  obtain ⟨B,hB,hx,hy⟩ := Modular.graph_approx hs.2 hh hg
  refine tendsto_nhds_unique (hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
    (((tendsto_const_nhds (x := q)).inner (𝕜 := ℂ) hx).congr fun n => ?_)
  simpa only [star_star] using (pair_commutant_star hp _ (star_mem (hB n))).symm

/-- Adjointness in the antilinear convention. Testing just simultaneous
magnetic approximants recovers the whole adjoint graph. -/
theorem HasPairCore.adjoint_graph_iff (ho : HasPairCore R O)
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R)) :
    Modular.Graph (Modular.standard hs.1 hs.2).symplComp x y ↔
      ∀ v q, (v,q) ∈ (pairSpan R O).topologicalClosure → ⟪y,v⟫_ℂ = ⟪q,x⟫_ℂ := by
  refine ⟨fun hg _ _ => adjoint_graph_pair hs hg, fun hp => ?_⟩
  apply commutant_graph_of_pairing hs
  intro B hB hb
  simpa only [hb.star_eq] using (hp _ _ (ho.bounded_pair hB)).symm

theorem commutant_word_graph
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    {u : List (Submodule ℂ (Double.Space (GNS.space R)))}
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G (Edge.localAlg R O).commutant)
    (hx : Acts u (GNS.vacuum R) x) (hy : ActsStar u (GNS.vacuum R) y) :
    Modular.Graph (Modular.standard hs.1 hs.2).symplComp x y := by
  apply commutant_graph_of_pairing hs
  simpa only [VonNeumannAlgebra.commutant_commutant] using word_pair ha hx hy

/-- In particular the formal adjoint word, applied to the same vacuum,
is the value of the adjoint Tomita operator. -/
theorem commutant_joint_graph
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (hΩ : J.vacuum.val = GNS.vacuum R)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O).commutant a) :
    Modular.Graph (Modular.standard hs.1 hs.2).symplComp (J.vector w)
      (J.vector (J.starWord w)) := by
  obtain ⟨u,hu,hx,hy⟩ := local_word J _ w ha
  rw [hΩ] at hx hy
  exact commutant_word_graph hs hu hx hy

/-- The support region of the complementary word may be chosen separately.
Its affiliation is tested against the commutant of the given algebra. -/
theorem commutant_local_graph
    (hs : Modular.Inclusion.StandardAt (Edge.localAlg R O) (GNS.vacuum R))
    (hJ : J.IsRegular) (hΩ : J.vacuum.val = GNS.vacuum R)
    {P : Set (Point 2)} (hw : JointField.IsLocalWord P w)
    (ha : ∀ a ∈ w, J.AffiliatedOn a.1 P (Edge.localAlg R O).commutant ∨
      J.AffiliatedOn (J.adjoint a.1) P (Edge.localAlg R O).commutant) :
    Modular.Graph (Modular.standard hs.1 hs.2).symplComp (J.vector w)
      (J.vector (J.starWord w)) :=
  commutant_joint_graph hs hΩ (localSlots_of_word hJ hw ha)

end StressTensor.IsingIII.StarCore
end
