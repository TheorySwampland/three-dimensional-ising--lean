module

public import UniqueCFT.Conformal.Strict.DiagonalMap

/-! Adjoints of the ambient diagonal maps read a single averaged
coefficient. Taking the adjoint of the observed block exchanges the
two maps with labels f and f*. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification
open scoped Classical InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q F : VonNeumannAlgebra H} {Ω : H} {n : ℕ} (e : Chart F n)
    {X f : H →L[ℂ] H}

theorem Chart.erase_cycle (hf : f ∈ F) (X : H →L[ℂ] H) :
    e.erase (f*X) = e.erase (X*f) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let ρ : Form H := {
    toFun := fun Z => ⟪x,Z y⟫_ℂ
    map_add' := fun _ _ => inner_add_right _ _ _
    map_smul' := fun _ _ => inner_smul_right _ _ _ }
  exact e.average_cycle ρ hf X

namespace FiniteChain.Panel
variable (r : Panel H)

theorem diagonalMap_inner (ha : (r.row 1).form = e.average (expect Ω))
    (hF : UniqueCFT.Modular.Cyclic F.commutant Ω)
    (f : H →L[ℂ] H) {Z : r.Total →L[ℂ] r.Total} {N : VonNeumannAlgebra H}
    (hZ : Z ∈ r.algebra N) {z : H →L[ℂ] H} (hz : entry Z 1 1 = diag r.Label z) (x : H) :
    ⟪r.diagonalMap F Ω f x, Z r.vacuum⟫_ℂ = ⟪x,e.erase (star f * z) Ω⟫_ℂ := by
  apply closure_minimal _ (isClosed_eq
    ((r.diagonalMap F Ω f).continuous.inner (continuous_const (y := Z r.vacuum)))
    (continuous_id.inner (continuous_const (y := e.erase (star f * z) Ω)))) (hF x)
  rintro _ ⟨Y,rfl⟩
  change ⟪r.diagonalMap F Ω f (Y.val Ω),_⟫_ℂ = _
  rw [diagonalMap_apply e r ha hF f Y.property]
  exact diagonal_inner e r ha f Y.property hZ hz

theorem diagonalMap_adjoint (ha : (r.row 1).form = e.average (expect Ω))
    (hF : UniqueCFT.Modular.Cyclic F.commutant Ω)
    (f : H →L[ℂ] H) {Z : r.Total →L[ℂ] r.Total} {N : VonNeumannAlgebra H}
    (hZ : Z ∈ r.algebra N) {z : H →L[ℂ] H} (hz : entry Z 1 1 = diag r.Label z) :
    ContinuousLinearMap.adjoint (r.diagonalMap F Ω f) (Z r.vacuum) =
      e.erase (star f * z) Ω := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact diagonalMap_inner e r ha hF f hZ hz x

theorem diagonalMap_adjoint_pair (ha : (r.row 1).form = e.average (expect Ω))
    (hF : UniqueCFT.Modular.Cyclic F.commutant Ω) (hQ : Apart F Q)
    (hn : n ≠ 0) (hf : f ∈ F) {Z : r.Total →L[ℂ] r.Total}
    (hZ : Z ∈ r.algebra (join F Q)) :
    ∃ Y ∈ Q, ContinuousLinearMap.adjoint (r.diagonalMap F Ω f) (Z r.vacuum) = Y Ω ∧
      ContinuousLinearMap.adjoint (r.diagonalMap F Ω (star f)) (star Z r.vacuum) = star Y Ω := by
  obtain ⟨z,hz,hz'⟩ := mem_lift.mp (entry_mem hZ 1 1)
  have ht : entry (star Z) 1 1 = diag r.Label (star z) := by rw [entry_star,← hz',diag_star]
  refine ⟨e.erase (star f * z),e.erase_mem hn hQ (mul_mem (le_join_left _ _ (star_mem hf)) hz),
    diagonalMap_adjoint e r ha hF f hZ hz'.symm,?_⟩
  rw [diagonalMap_adjoint e r ha hF (star f) (star_mem hZ) ht,← e.erase_star,
    star_mul,star_star,e.erase_cycle hf]

end FiniteChain.Panel
end UniqueCFT.Entropy.PulseWord.Algebra
end
