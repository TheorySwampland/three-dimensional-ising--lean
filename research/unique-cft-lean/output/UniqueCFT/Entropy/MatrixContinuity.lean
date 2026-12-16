module

public import UniqueCFT.Entropy.SSA.Definition
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy is continuous on the real symmetric matrices of a fixed finite
size, including at singular matrices. This uses continuous functional
calculus for the function x ↦ x log x extended by zero at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem entropy_trace_cfc {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    entropy A = -(cfc (fun x : ℝ => x * Real.log x) A).trace := by
  rw [entropy_eq h, h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rfl

theorem continuousOn_entropy :
    ContinuousOn (entropy (ι := ι)) {A | A.IsHermitian} := by
  have h : ContinuousOn (fun A : Matrix ι ι ℝ => cfc (fun x : ℝ => x * Real.log x) A)
      {A | A.IsHermitian} :=
    ContinuousOn.cfc_of_mem_nhdsSet _ (s := Set.univ) Filter.univ_mem
      continuousOn_id (fun _ h => isHermitian_iff_isSelfAdjoint.mp h)
      Real.continuous_mul_log.continuousOn
  have ht : Continuous (fun A : Matrix ι ι ℝ => A.trace) := continuous_id.matrix_trace
  exact (ht.comp_continuousOn h).neg.congr (fun _ hA => entropy_trace_cfc hA)

theorem tendsto_entropy {α : Type*} {l : Filter α}
    {M : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} (h : Tendsto M l (𝓝 A))
    (hM : ∀ᶠ i in l, (M i).IsHermitian) (hA : A.IsHermitian) :
    Tendsto (fun i => entropy (M i)) l (𝓝 (entropy A)) :=
  (continuousOn_entropy A hA).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hM⟩)

end UniqueCFT.Entropy
end
