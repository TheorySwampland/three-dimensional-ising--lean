module

public import StressTensor.IsingIII.StarCore.Affiliation
public import StressTensor.IsingIII.StarCore.Basic
public import StressTensor.IsingIII.StarCore.Sequence.Main
public import StressTensor.IsingIII.StarCore.Complement.Main

/-! Simultaneous approximation of words of a common-domain field.
The input on each slot is affiliation at the original magnetic algebra.
The two limits have one and the same sequence of local polynomials. -/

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

/-- For any open set, closure membership implies the full weak
adjoint identity. The core property gives the converse. -/
theorem HasPairCore.iff_commutant (ho : HasPairCore R O) {x y : GNS.space R} :
    (x,y) ∈ (pairSpan R O).topologicalClosure ↔
      ∀ B ∈ (Edge.localAlg R O).commutant,
        ⟪B (GNS.vacuum R), x⟫_ℂ = ⟪y, star B (GNS.vacuum R)⟫_ℂ := by
  refine ⟨pair_commutant_star, fun h => ho x y ?_⟩
  intro B hB hs
  rw [h B hB, hs.star_eq]

theorem HasPairCore.graph_word (ho : HasPairCore R O)
    {u : List (Submodule ℂ (Double.Space (GNS.space R)))} {x y : GNS.space R}
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G (Edge.localAlg R O))
    (hx : Acts u (GNS.vacuum R) x) (hy : ActsStar u (GNS.vacuum R) y) :
    (x,y) ∈ (pairSpan R O).topologicalClosure :=
  ho x y (word_pair ha hx hy)

/-- In a field word the factors need not be symmetric. The adjoint
restriction on the common domain is sufficient. -/
theorem HasPairCore.joint_word (ho : HasPairCore R O) (hΩ : J.vacuum.val = GNS.vacuum R)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    (J.vector w, J.vector (J.starWord w)) ∈ (pairSpan R O).topologicalClosure := by
  obtain ⟨u, hu, hx, hy⟩ := local_word J _ w ha
  rw [hΩ] at hx hy
  exact ho.graph_word hu hx hy

/-- Direct version for a given list of affiliated closures. -/
theorem HasPairCore.original_word (ho : HasPairCore R O) (hJ : J.IsRegular)
    (hΩ : J.vacuum.val = GNS.vacuum R)
    (ha : ∀ a ∈ w, IsAffiliated (J.letterOp a) (Edge.localAlg R O)) :
    (J.vector w, J.vector (J.starWord w)) ∈ (pairSpan R O).topologicalClosure :=
  ho.joint_word hΩ fun a h => localSlot_of_affiliated hJ (ha a h)

/-- Each component may be an original field or its formal adjoint. -/
theorem HasPairCore.local_pair (ho : HasPairCore R O) (hJ : J.IsRegular)
    (hΩ : J.vacuum.val = GNS.vacuum R) (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    (J.vector w, J.vector (J.starWord w)) ∈ (pairSpan R O).topologicalClosure :=
  ho.joint_word hΩ (localSlots_of_word hJ hw ha)

/-- Explicit finite lists of complex coefficients and local real words.
Only vacuum convergence of the polynomials and their adjoints is asserted. -/
theorem HasPairCore.local_sequence (ho : HasPairCore R O) (hJ : J.IsRegular)
    (hΩ : J.vacuum.val = GNS.vacuum R) (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    ∃ P : ℕ → List (ℂ × List RealTest),
      (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2) ∧
      Tendsto (fun n => eval R (P n)) atTop (𝓝 (J.vector w)) ∧
      Tendsto (fun n => evalStar R (P n)) atTop (𝓝 (J.vector (J.starWord w))) :=
  sequence_of_mem (ho.local_pair hJ hΩ hw ha)

end StressTensor.IsingIII.StarCore
end
