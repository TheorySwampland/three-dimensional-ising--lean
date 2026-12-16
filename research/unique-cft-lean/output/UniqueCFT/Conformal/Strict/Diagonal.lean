module

public import UniqueCFT.Conformal.Strict.DiagonalGraph
public import UniqueCFT.Conformal.Strict.DiagonalOrbit
public import UniqueCFT.Conformal.Strict.Stable

/-! Modular conjugation on the averaged middle diagonal block. The
ambient vector map is independent of the partner algebra, and its full
image lies in every compatible standard corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open UniqueCFT.Modular
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q L F : VonNeumannAlgebra H} {Ω : H} {n : ℕ}

/-- The dense common vacuum orbit of Q and its commutant admits
algebraic witnesses in the amplified representation. Closedness then
gives the support assertion on all of H. -/
theorem diagonalMap_mem (e : Chart F n) (r : Panel H)
    (ha : (r.row 1).form = e.average (expect Ω))
    (a : Corner (r.algebra (join F Q)) r.vacuum)
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hF : Apart F Q) (hn : n ≠ 0) {f : H →L[ℂ] H} (hf : f ∈ F) (x : H) :
    r.diagonalMap F Ω f x ∈ a.K := by
  let U := r.diagonalMap F Ω f
  let K : ClosedSubmodule ℂ H :=
    ⟨a.K.toSubmodule.comap U.toLinearMap,a.K.isClosed.preimage U.continuous⟩
  apply dense_common_orbit hQ hQ' (K := K) _ x
  intro Y hY B hB he
  change r.diagonalMap F Ω f (Y Ω) ∈ a.K
  rw [diagonalMap_apply e r ha (commutant_cyclic hQ hF) _ (hF.symm hY)]
  exact a.preserve
    (r.block_mem 1 1 (mul_mem (le_join_left _ _ hf) (le_join_right _ _ hY)))
    (diagonal_rightOrbit e r hn ha hF hf hY hB he) a.home

theorem diagonal_polar_val (e : Chart F n) (r : Panel H)
    (ha : (r.row 1).form = e.average (expect Ω))
    (a : Corner (r.algebra (join F Q)) r.vacuum)
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hF : Apart F Q) (hn : n ≠ 0) {f Y : H →L[ℂ] H} (hf : f ∈ F) (hY : Y ∈ Q) :
    (polar (standard a.cyclic a.dual) (a.compress (r.block 1 1 (f*Y)) a.point)).val =
      r.diagonalMap F Ω (star f) (polar (standard hQ hQ') (Y Ω)) := by
  rw [← diagonalCorner_apply e r a ha hQ hF f hY,
    diagonal_polar e r a ha hQ hQ' hF hn hf]
  exact Submodule.starProjection_eq_self_iff.mpr
    (diagonalMap_mem e r ha a hQ hQ' hF hn (star_mem hf) _)

/-- Equality in the original modular conjugations passes to the
averaged reference row on arbitrary standard corners. -/
theorem diagonal_eq (e : Chart F n) (r : Panel H)
    (ha : (r.row 1).form = e.average (expect Ω))
    (a : Corner (r.algebra (join F Q)) r.vacuum)
    (b : Corner (r.algebra (join F L)) r.vacuum)
    (hQ : UniqueCFT.Modular.Cyclic Q Ω) (hQ' : UniqueCFT.Modular.Cyclic Q.commutant Ω)
    (hL : UniqueCFT.Modular.Cyclic L Ω) (hL' : UniqueCFT.Modular.Cyclic L.commutant Ω)
    (hFQ : Apart F Q) (hFL : Apart F L) (hn : n ≠ 0)
    {f Y Z : H →L[ℂ] H} (hf : f ∈ F) (hY : Y ∈ Q) (hZ : Z ∈ L)
    (he : polar (standard hQ hQ') (Y Ω) = polar (standard hL hL') (Z Ω)) :
    (polar (standard a.cyclic a.dual) (a.compress (r.block 1 1 (f*Y)) a.point)).val =
      (polar (standard b.cyclic b.dual) (b.compress (r.block 1 1 (f*Z)) b.point)).val := by
  rw [diagonal_polar_val e r ha a hQ hQ' hFQ hn hf hY,
    diagonal_polar_val e r ha b hL hL' hFL hn hf hZ,he]

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
