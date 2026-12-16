module

public import UniqueCFT.Conformal.Strict.DiagonalEntry
public import UniqueCFT.Conformal.Strict.Lift
public import UniqueCFT.Analysis.Modular.Generation.Pair

/-! The diagonal map takes Tomita graph pairs to graph pairs on the
corner. Its adjoint reads the averaged diagonal coefficient and hence
takes graph pairs back to the original space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open UniqueCFT.Modular Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q F : VonNeumannAlgebra H} {Ω : H} {n : ℕ} (e : Chart F n) (r : Panel H)
    (a : Corner (r.algebra (join F Q)) r.vacuum)
    {f X : H →L[ℂ] H}

/-- Project the common ambient map to any standard corner. -/
def diagonalCorner (Ω : H) (f : H →L[ℂ] H) : H →L[ℂ] a.K :=
  a.K.toSubmodule.orthogonalProjectionOnto.comp (r.diagonalMap F Ω f)

theorem diagonalCorner_apply (ha : (r.row 1).form = e.average (expect Ω))
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hF : Apart F Q)
    (f : H →L[ℂ] H) (hX : X ∈ Q) :
    r.diagonalCorner a Ω f (X Ω) = a.compress (r.block 1 1 (f*X)) a.point := by
  rw [diagonalCorner,ContinuousLinearMap.comp_apply,
    diagonalMap_apply e r ha (commutant_cyclic hQ hF) f (hF.symm hX)]
  rfl

theorem diagonalCorner_adjoint (Ω : H) (f : H →L[ℂ] H) (x : a.K) :
    ContinuousLinearMap.adjoint (r.diagonalCorner a Ω f) x =
      ContinuousLinearMap.adjoint (r.diagonalMap F Ω f) x.val := by
  rw [diagonalCorner,ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

theorem diagonal_graph (ha : (r.row 1).form = e.average (expect Ω))
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hF : Apart F Q) (hf : f ∈ F)
    (x y : H) (hxy : Graph (standard hQ hQ') x y) :
    Graph (standard a.cyclic a.dual) (r.diagonalCorner a Ω f x)
      (r.diagonalCorner a Ω (star f) y) := by
  obtain ⟨Y,hY,hx,hy⟩ := graph_approx hQ hQ' hxy
  have h₁ := ((r.diagonalCorner a Ω f).continuous.tendsto _).comp hx
  have h₂ := ((r.diagonalCorner a Ω (star f)).continuous.tendsto _).comp hy
  apply (Graph.closed (standard a.cyclic a.dual)).mem_of_tendsto (h₁.prodMk_nhds h₂)
  apply Eventually.of_forall
  intro j
  have hm : f * Y j ∈ join F Q :=
    mul_mem (le_join_left _ _ hf) (le_join_right _ _ (hY j))
  have hG := local_graph a.cyclic a.dual (a.mem (r.block_mem 1 1 hm))
  change Graph _ (r.diagonalCorner a Ω f (Y j Ω)) (r.diagonalCorner a Ω (star f) (star (Y j) Ω))
  rw [diagonalCorner_apply e r a ha hQ hF _ (hY j),
    diagonalCorner_apply e r a ha hQ hF _ (star_mem (hY j))]
  rw [a.star_compress,r.block_star,star_mul,
    VonNeumannAlgebra.mem_commutant_iff.mp (hF (star_mem hf)) _ (star_mem (hY j))] at hG
  exact hG

theorem diagonal_adjoint_graph (ha : (r.row 1).form = e.average (expect Ω))
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hF : Apart F Q) (hn : n ≠ 0) (hf : f ∈ F)
    (z w : a.K) (hzw : Graph (standard a.cyclic a.dual) z w) :
    Graph (standard hQ hQ') (ContinuousLinearMap.adjoint (r.diagonalCorner a Ω f) z)
      (ContinuousLinearMap.adjoint (r.diagonalCorner a Ω (star f)) w) := by
  rw [diagonalCorner_adjoint,diagonalCorner_adjoint]
  let U := ContinuousLinearMap.adjoint (r.diagonalMap F Ω f)
  let V := ContinuousLinearMap.adjoint (r.diagonalMap F Ω (star f))
  let D : Set (r.Total × r.Total) := {p | Graph (standard hQ hQ') (U p.1) (V p.2)}
  have hD : IsClosed D := (Graph.closed (standard hQ hQ')).preimage
    ((U.continuous.comp continuous_fst).prodMk (V.continuous.comp continuous_snd))
  apply a.graph_lift hzw hD
  intro Z hZ
  obtain ⟨Y,hY,hu,hv⟩ := diagonalMap_adjoint_pair e r ha
    (commutant_cyclic hQ hF) hF hn hf hZ
  change Graph _ (U (Z r.vacuum)) (V (star Z r.vacuum))
  unfold U V
  rw [hu,hv]
  exact local_graph hQ hQ' hY

theorem diagonal_polar (ha : (r.row 1).form = e.average (expect Ω))
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hF : Apart F Q) (hn : n ≠ 0) (hf : f ∈ F) (x : H) :
    polar (standard a.cyclic a.dual) (r.diagonalCorner a Ω f x) =
      r.diagonalCorner a Ω (star f) (polar (standard hQ hQ') x) :=
  polar_of_graph_pair _ _ _ _ (diagonal_graph e r a ha hQ hQ' hF hf)
    (diagonal_adjoint_graph e r a ha hQ hQ' hF hn hf) x

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
