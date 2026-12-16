module

public import UniqueCFT.Lattice.Report.Null.Relabel

/-! Angular and letter symmetry of log likelihood differences
passes to closed linear spans and to every finite coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] {r : Relabel Y}
    {w : Weight} {E : Set (Space Y)}

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem symmetric_of_span (hE : ∀ u ∈ E, r.Symmetric w u)
    {v : Space Y} (hv : v ∈ (Submodule.span ℝ E).topologicalClosure) :
    r.Symmetric w v := by
  intro x b c
  let D := (read w (Function.update (r.table x) 0 (r.letter b)) -
    read w (Function.update (r.table x) 0 (r.letter c))) -
    (read w (Function.update x 0 b) - read w (Function.update x 0 c))
  have hh : E ⊆ (D.ker : Set (Space Y)) :=
    fun _ hu => sub_eq_zero.mpr (hE _ hu x b c)
  have hk : (Submodule.span ℝ E).topologicalClosure ≤ D.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hh) D.isClosed_ker
  exact sub_eq_zero.mp (hk hv : D v = 0)

theorem symmetricRing_of_span (hE : ∀ u ∈ E, r.Symmetric w u)
    {q : A ⊗[ℝ] Space Y}
    (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ E).topologicalClosure) :
    r.SymmetricRing w q :=
  fun l => symmetric_of_span hE (h l)

end UniqueCFT.Report.Null.Relabel
end
