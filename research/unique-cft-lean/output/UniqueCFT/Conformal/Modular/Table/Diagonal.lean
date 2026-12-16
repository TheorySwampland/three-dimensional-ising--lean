module

public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Analysis.Modular.Limit.Projection
public import UniqueCFT.Entropy.WordInner
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Simultaneous recovery on finitely many moving real subspaces.
A single diagonal keeps every outer matrix index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Approximating operators and their adjoints on the vacuum yields
recovery of the real self-adjoint vacuum subspace. -/
theorem real_inner {Ω : H} {M : VonNeumannAlgebra H} {N : ℕ → VonNeumannAlgebra H}
    (h : Inner Ω N M) :
    localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) atTop := by
  intro x hx
  refine closure_minimal ?_ (innerLimit (fun i => localSpace (N i) Ω) atTop).isClosed hx
  rintro _ ⟨A, ha, hs, rfl⟩
  obtain ⟨f, hf, ht, ht'⟩ := h.approx _ ha
  rw [hs.star_eq] at ht'
  have he := (ht.add ht').const_smul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) • (A Ω + A Ω) = A Ω by module] at he
  apply innerLimit_of_tendsto he
  exact Eventually.of_forall fun i =>
    (localSpace (N i) Ω).smul_mem (1 / 2 : ℝ) (split_vacuum (hf i) Ω).1

variable [TopologicalSpace.SeparableSpace H]

private theorem tests {S T : ClosedSubmodule ℝ H}
    (h : ∀ j, proj S (TopologicalSpace.denseSeq H j) ∈ T) : S ≤ T := by
  intro x hx
  have he : proj S x ∈ T := by
    refine closure_minimal ?_ (T.isClosed.preimage (proj S).continuous)
      (TopologicalSpace.denseRange_denseSeq H x)
    rintro _ ⟨i, rfl⟩
    exact h i
  rwa [proj_eq_self.mpr hx] at he

/-- Diagonalize the inner approximation simultaneously in every corner.
The moving spaces need not be monotone in either index. -/
theorem diagonal {ι : Type*} [Fintype ι] {S : ι → ClosedSubmodule ℝ H}
    {T : ι → ℕ → ClosedSubmodule ℝ H} {U : ι → ℕ → ℕ → ClosedSubmodule ℝ H}
    (hT : ∀ i, S i ≤ innerLimit (T i) atTop)
    (hU : ∀ i m, T i m ≤ innerLimit (U i m) atTop) :
    ∃ k : ℕ → ℕ, ∀ i, S i ≤ innerLimit (fun m => U i m (k m)) atTop := by
  let d i j := proj (S i) (TopologicalSpace.denseSeq H j)
  let y i m j := proj (T i m) (d i j)
  let ε (m : ℕ) := 1 / ((m : ℝ) + 1)
  have ht (i j) : Tendsto (fun m => y i m j) atTop (𝓝 (d i j)) :=
    mem_innerLimit.mp (hT i (proj_mem (S i) _))
  have hg (m : ℕ) : ∀ᶠ k in atTop, ∀ i, ∀ j ∈ Finset.range m,
      dist (proj (U i m k) (y i m j)) (y i m j) < ε m := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finset _).mpr
    intro j _
    exact Metric.tendsto_nhds.mp (mem_innerLimit.mp (hU i m (proj_mem (T i m) (d i j))))
      _ (by unfold ε; positivity)
  choose k hk using fun m => (hg m).exists
  refine ⟨k, fun i => tests fun j => ?_⟩
  have he : Tendsto (fun m => dist (proj (U i m (k m)) (y i m j)) (y i m j)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop j] with m hm
    exact (hk m i j (Finset.mem_range.mpr hm)).le
  exact innerLimit_of_tendsto ((tendsto_iff_of_dist he).mpr (ht i j))
    (Eventually.of_forall fun _ => proj_mem _ _)

end UniqueCFT.Modular.Table
end
