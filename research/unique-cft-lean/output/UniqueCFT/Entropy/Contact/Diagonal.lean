module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cofinal diagonal choice for trial data. The index of the box is
chosen once at each outer index. It works for all limiting tests,
including noncountable families with separable scalar data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open TopologicalSpace Metric Set Filter
open scoped Topology

/-- A single common subsequence and cofinal box choice suffice if every
finite list of targets can be approximated with arbitrary accuracy at
arbitrarily late indices. -/
theorem simultaneous_diagonal {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {S : Set X} {U : ℕ → ℕ → Set X} (hs : S.Nonempty) (hu : ∀ i j, (U i j).Nonempty)
    (b : ℕ → ℕ)
    (h : ∀ F : Finset X, (∀ x ∈ F, x ∈ S) → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ j in atTop, ∃ m ≥ b j, ∀ x ∈ F, ∃ y ∈ U j m, dist x y < ε) :
    ∃ ψ m : ℕ → ℕ, StrictMono ψ ∧ (∀ n, b (ψ n) ≤ m n) ∧
      ∀ x ∈ S, ∃ y : ℕ → X, (∀ n, y n ∈ U (ψ n) (m n)) ∧ Tendsto y atTop (𝓝 x) := by
  classical
  have : Nonempty S := hs.to_subtype
  let z := denseSeq S
  let F (n : ℕ) := (Finset.range n).image (fun i => (z i).val)
  have hf (n : ℕ) : ∀ x ∈ F n, x ∈ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (z i).property
  let δ (n : ℕ) := 1/((n : ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ,hψ,hg⟩ := extraction_forall_of_frequently fun n => h (F n) (hf n) _ (hp n)
  choose m hm hm' using hg
  refine ⟨ψ,m,hψ,hm,?_⟩
  intro x hx
  let V (n : ℕ) := U (ψ n) (m n)
  have he (n : ℕ) : ∃ y ∈ V n, dist x y < infDist x (V n) + δ n :=
    (infDist_lt_iff (hu _ _)).mp (lt_add_of_pos_right _ (hp n))
  choose y hy hd using he
  refine ⟨y,hy,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨i,hi⟩ := (denseRange_denseSeq S).exists_dist_lt ⟨x,hx⟩ (half_pos hε)
  change dist x (z i).val < ε/2 at hi
  filter_upwards [eventually_gt_atTop i,ht.eventually_lt_const (show 0 < ε/4 by positivity)]
    with n hn hn'
  have hmem : (z i).val ∈ F n := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
  obtain ⟨t,ht,ht'⟩ := hm' n _ hmem
  have hle : infDist x (V n) ≤ dist x (z i).val + dist (z i).val t :=
    (infDist_le_dist_of_mem ht).trans (dist_triangle _ _ _)
  rw [dist_comm]
  linarith only [hi,hn',ht',hle,hd n]

end UniqueCFT.Entropy.Sweep
end
