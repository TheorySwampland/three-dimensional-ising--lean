module

public import UniqueCFT.Field.Ordered.WedgeBoundary
public import UniqueCFT.Field.Ordered.WedgePatch

/-! Cyclicity for strictly ordered spacelike windows in a fixed right
wedge. At each degree one product patch suffices by the spectral
uniqueness theorem. The degree-zero word supplies the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule
open scoped ComplexInnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

theorem inner_zero_of_wedge_orthogonal {u : space R} (hu : u ∈ (wedgeSpan R)ᗮ)
    (φ : Test 2 n) : ⟪u, h.joint n φ⟫ = 0 := by
  obtain ⟨w, x, hw⟩ := WedgeWord.exists_patch n
  refine h.joint_zero_of_ball u x (by norm_num : (0 : ℝ) < 1 / 2) ?_ φ
  intro ψ hs
  have he : w.cut ψ = ψ := by
    apply SchwartzMap.ext
    intro y
    rw [w.cut_apply]
    by_cases hy : ψ y = 0
    · rw [hy, mul_zero]
    rw [hw y (hs hy), one_mul]
  have hm := h.wedge_cut_mem w ψ
  rw [he] at hm
  exact (mem_orthogonal' _ _).mp hu _ hm

include h in
theorem wedgeSpan_eq_top : wedgeSpan R = ⊤ := by
  let : (wedgeSpan R).HasOrthogonalProjection := by unfold wedgeSpan; infer_instance
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun u hu => ?_
  have hv (v : List (Letter 2)) : ⟪u, vector R v⟫ = 0 := by
    have he : h.joint _ (tensor v) = vector R v :=
      h.realization.injective ((h.realization_joint _).trans (h.realization_vector v).symm)
    rw [← he]
    exact h.inner_zero_of_wedge_orthogonal hu _
  have hz (w : space R) : ⟪u, w⟫ = 0 :=
    (Wick.total_words R).induction (P := fun y => ⟪u, y⟫ = 0)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      hv (inner_zero_right _)
      (fun _ _ ha hb => by rw [inner_add_right, ha, hb, zero_add])
      (fun _ _ ha => by rw [inner_smul_right, ha, mul_zero]) w
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (hz u)

include h in
theorem total_wedge_words :
    Dense (Submodule.span ℂ (Set.range (fun u : Σ n, WedgeWord n =>
      WedgeWord.vector R u.2)) : Set (space R)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr h.wedgeSpan_eq_top

end UniqueCFT.GNS.Spectrum.Wick.Pair
end
