module

public import StressTensor.IsingIII.StarCore.Basic
public import StressTensor.IsingIII.StarCore.Word.Main
public import UniqueCFT.Conformal.Diamond.LocalPair

/-! Testing magnetic polynomial pairs against the full commutant.
Simultaneous approximation in the local algebra then gives the matrix
element of any graph word affiliated with the complementary algebra. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace

variable {R : WightmanFamily 2} {O : Set (Point 2)} {x y v w : GNS.space R}

/-- The conjugate coefficient in the second coordinate cancels the
conjugation of the left argument of the inner product. -/
theorem pair_commutant_star (hp : (x, y) ∈ (pairSpan R O).topologicalClosure) :
    ∀ B ∈ (Edge.localAlg R O).commutant,
      ⟪B (GNS.vacuum R), x⟫_ℂ = ⟪y, star B (GNS.vacuum R)⟫_ℂ := by
  intro B hB
  have hc : IsClosed {p : GNS.space R × GNS.space R |
      ⟪B (GNS.vacuum R), p.1⟫_ℂ = ⟪p.2, star B (GNS.vacuum R)⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine hc.closure_subset_iff.mpr ?_ hp
  intro p h
  change ⟪B (GNS.vacuum R), p.1⟫_ℂ = ⟪p.2, star B (GNS.vacuum R)⟫_ℂ
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨c, u, hu, rfl⟩ := h
    have he := Edge.move_word R hB (u := u) hu []
    rw [List.append_nil] at he
    simp only [map_smul, inner_smul_right, inner_smul_left, starRingEnd_self_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (c * ·) he
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_left, hp, hq]
  | smul r p _ hp =>
    change ⟪B (GNS.vacuum R), r • p.1⟫_ℂ = ⟪r • p.2, star B (GNS.vacuum R)⟫_ℂ
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, hp]

/-- Both components are approximated along the very same sequence of
bounded local operators and their adjoints. -/
theorem bounded_of_pair
    (hc : Modular.Cyclic (Edge.localAlg R O) (GNS.vacuum R))
    (hd : Modular.Cyclic (Edge.localAlg R O).commutant (GNS.vacuum R))
    (hp : (x, y) ∈ (pairSpan R O).topologicalClosure) :
    ∃ Y : ℕ → GNS.space R →L[ℂ] GNS.space R, (∀ n, Y n ∈ Edge.localAlg R O) ∧
      Tendsto (fun n => Y n (GNS.vacuum R)) atTop (𝓝 x) ∧
      Tendsto (fun n => star (Y n) (GNS.vacuum R)) atTop (𝓝 y) := by
  apply Diamond.bounded_of_local_pair hc hd
  intro B hB hs
  rw [pair_commutant_star hp B hB, hs.star_eq]

/-- A bounded approximating sequence can be tested against a complementary
word one term at a time, without taking a product on a new domain. -/
theorem complement_word_pair_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x y v w : E}
    {u : List (Submodule ℂ (Double.Space E))} {Y : ℕ → E →L[ℂ] E}
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M.commutant)
    (hx : Acts u Ω x) (hy : ActsStar u Ω y) (hY : ∀ n, Y n ∈ M)
    (hv : Tendsto (fun n => Y n Ω) atTop (𝓝 v))
    (hw : Tendsto (fun n => star (Y n) Ω) atTop (𝓝 w)) :
    ⟪y, v⟫_ℂ = ⟪w, x⟫_ℂ := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) hv)
    ((hw.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))).congr fun n => ?_)
  have hn : star (Y n) ∈ M.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact star_mem (hY n)
  simpa only [star_star] using word_pair_star ha hx hy _ hn

/-- The reversed adjoint word pairs with every vector pair in the
closed real span of local magnetic polynomial pairs. -/
theorem complement_word_pair
    {u : List (Submodule ℂ (Double.Space (GNS.space R)))}
    (hc : Modular.Cyclic (Edge.localAlg R O) (GNS.vacuum R))
    (hd : Modular.Cyclic (Edge.localAlg R O).commutant (GNS.vacuum R))
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G (Edge.localAlg R O).commutant)
    (hx : Acts u (GNS.vacuum R) x) (hy : ActsStar u (GNS.vacuum R) y)
    (hp : (v, w) ∈ (pairSpan R O).topologicalClosure) :
    ⟪y, v⟫_ℂ = ⟪w, x⟫_ℂ := by
  obtain ⟨Y, hY, hv, hw⟩ := bounded_of_pair hc hd hp
  exact complement_word_pair_of_tendsto ha hx hy hY hv hw

end StressTensor.IsingIII.StarCore
end
