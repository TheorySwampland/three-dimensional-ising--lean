module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.DFinsupp

/-! Bounds on an operator preserving the eigenspaces of a compact symmetric
operator extend to the whole real Hilbert space by Pythagoras and density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Module.End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T A : H →L[ℝ] H}

omit [CompleteSpace H] in
private theorem norm_sum (ht : T.IsSymmetric) (f : ℝ → H)
    (hf : ∀ b, f b ∈ eigenspace T.toLinearMap b) (s : Finset ℝ) :
    ‖∑ b ∈ s, f b‖^2 = ∑ b ∈ s, ‖f b‖^2 :=
  ht.orthogonalFamily_eigenspaces.norm_sum (fun b => ⟨f b,hf b⟩) s

theorem norm_of_eigen (hc : IsCompactOperator T) (ht : T.IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b : ℝ, ∀ x, T x = b • x → T (A x) = b • A x ∧ ‖A x‖ ≤ C*‖x‖)
    (x : H) : ‖A x‖ ≤ C*‖x‖ := by
  let V : Submodule ℝ H := ⨆ b, eigenspace T.toLinearMap b
  have hd : Dense (V : Set H) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.orthogonal_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc ht
  have hz : IsClosed {y : H | ‖A y‖ ≤ C*‖y‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul continuous_id.norm)
  refine closure_minimal ?_ hz (hd x)
  intro y hy
  obtain ⟨u,hu,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun b => eigenspace T.toLinearMap b) y).mp hy
  have hm (b : ℝ) := h b (u b) (mem_eigenspace_iff.mp (hu b))
  have ha (b : ℝ) : A (u b) ∈ eigenspace T.toLinearMap b :=
    mem_eigenspace_iff.mpr (hm b).1
  change ‖A (∑ b ∈ u.support, u b)‖ ≤ C * ‖∑ b ∈ u.support, u b‖
  rw [map_sum,← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
    norm_sum ht _ ha,mul_pow,norm_sum ht _ hu,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hm b).2

end UniqueCFT.CompactBound
end
