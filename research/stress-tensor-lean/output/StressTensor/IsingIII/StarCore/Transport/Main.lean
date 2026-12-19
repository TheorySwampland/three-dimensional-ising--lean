module

public import StressTensor.IsingIII.StarCore.Basic
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Transport of the local magnetic adjoint core. The algebra inclusion
pulls commutant tests back, while the one-sided matching of local words
pulls the real span of simultaneous vacuum pairs back. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant mem_conjugate)
open scoped ComplexConjugate InnerProductSpace

variable {R : WightmanFamily 2} {O P : Set (Point 2)}

/-- Matching a word together with its reverse ensures that the diagonal
inverse unitary takes each generating pair to a generating pair.
Continuity then gives the assertion for simultaneous approximations. -/
theorem pairClosure_pullback (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hp : ∀ u, FieldIdentity.LocalWord P u → ∃ v, FieldIdentity.LocalWord O v ∧
      V (GNS.vector R v) = GNS.vector R u ∧
      V (GNS.vector R v.reverse) = GNS.vector R u.reverse)
    {x y : GNS.space R} (h : (x, y) ∈ (pairSpan R P).topologicalClosure) :
    (V.symm x, V.symm y) ∈ (pairSpan R O).topologicalClosure := by
  let W := (V.symm.toContinuousLinearEquiv.prodCongr V.symm.toContinuousLinearEquiv).restrictScalars ℝ
  suffices he : (pairSpan R P).topologicalClosure ≤
      (pairSpan R O).topologicalClosure.comap W.toLinearEquiv.toLinearMap from he h
  refine Submodule.topologicalClosure_minimal _ ?_
    ((pairSpan R O).isClosed_topologicalClosure.preimage W.continuous)
  apply Submodule.span_le.mpr
  rintro _ ⟨c, u, hu, rfl⟩
  obtain ⟨v, hv, h₁, h₂⟩ := hp u hu
  change (V.symm (c • GNS.vector R u), V.symm (conj c • GNS.vector R u.reverse)) ∈
    (pairSpan R O).topologicalClosure
  rw [← h₁, ← h₂, map_smul, map_smul, V.symm_apply_apply, V.symm_apply_apply]
  exact (pairSpan R O).le_topologicalClosure (pair_mem R hv c)

/-- Vacuum-preserving unitary transport only needs an inclusion of the
forward algebra, and a preimage for every local word and its reverse. -/
theorem HasPairCore.pullback (h : HasPairCore R P)
    (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (hv : V (GNS.vacuum R) = GNS.vacuum R)
    (hm : conjugate V (Edge.localAlg R O) ≤ Edge.localAlg R P)
    (hp : ∀ u, FieldIdentity.LocalWord P u → ∃ v, FieldIdentity.LocalWord O v ∧
      V (GNS.vector R v) = GNS.vector R u ∧
      V (GNS.vector R v.reverse) = GNS.vector R u.reverse) :
    HasPairCore R O := by
  intro x y hxy
  have ht : (V x, V y) ∈ (pairSpan R P).topologicalClosure := by
    apply h
    intro B hB hb
    have hB' : B ∈ (conjugate V (Edge.localAlg R O)).commutant :=
      VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
        VonNeumannAlgebra.mem_commutant_iff.mp hB A (hm hA)
    rw [conjugate_commutant, mem_conjugate] at hB'
    have hb' : IsSelfAdjoint (V.conjStarAlgEquiv.symm B) := by
      exact (V.conjStarAlgEquiv.symm.map_star' B).symm.trans
        (congrArg V.conjStarAlgEquiv.symm hb.star_eq)
    have he := hxy _ hB' hb'
    rw [V.symm_conjStarAlgEquiv_apply_apply, hv] at he
    rw [← V.symm.inner_map_map (B (GNS.vacuum R)) (V x),
      ← V.symm.inner_map_map (V y) (B (GNS.vacuum R)),
      V.symm_apply_apply, V.symm_apply_apply]
    exact he
  simpa only [V.symm_apply_apply] using pairClosure_pullback V hp ht

end StressTensor.IsingIII.StarCore
end
