module

public import UniqueCFT.Lattice.Strip.Window.Likelihood
public import UniqueCFT.Entropy.StateConvergence

/-! Two-sided likelihood bounds from odds in a conditional spin table.
The conditioning record may touch or overlap either of the two blocks.
Incompatible joint patterns disappear before any division is made. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Filter MeasureTheory Mixing
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {S E F : Finset ι} {C : ℝ}

theorem cylinder_union (S E : Finset ι) (x : ι → Bool) :
    cylinder (readPattern (S ∪ E) x) =
      cylinder (readPattern S x) ∩ cylinder (readPattern E x) := by
  ext y
  simp only [Set.mem_inter_iff, cylinder_eq, Finset.mem_union]
  grind

theorem tendsto_table {I : Type*} {l : Filter I}
    {μ : I → ProbabilityMeasure (ι → Bool)} (h : CylinderConverges μ l ν)
    (z : Pattern E) (x : Pattern S) (y : Pattern F) :
    Tendsto (fun n => pinnedTable (μ n) S F z x y) l (𝓝 (pinnedTable ν S F z x y)) := by
  unfold pinnedTable
  rcases ((cylinder x ∩ cylinder z) ∩ cylinder y).eq_empty_or_nonempty with hz | ⟨ω, hω⟩
  · simp only [hz, measureReal_empty]
    exact tendsto_const_nhds
  have hx : readPattern S ω = x := hω.1.1
  have he : readPattern E ω = z := hω.1.2
  have hy : readPattern F ω = y := hω.2
  rw [← hx, ← he, ← hy, ← cylinder_union, ← cylinder_union]
  exact h _ _

private theorem table_inequalities {A B : Type*} [Fintype A] [Fintype B]
    {P : A → B → ℝ} (h : CrossRatioBound P C) (x : A) (y : B) :
    (∑ j, P x j) * (∑ i, P i y) ≤ C * (P x y * ∑ i, ∑ j, P i j) ∧
    P x y * (∑ i, ∑ j, P i j) ≤ C * ((∑ j, P x j) * ∑ i, P i y) := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h x i j y
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h x i y j
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hl hu
  exact ⟨hl, hu⟩

/-- With a common conditioning pattern the total mass of the table
is the probability of that pattern. -/
theorem table_total (ν : ProbabilityMeasure (ι → Bool)) (S F : Finset ι) (z : Pattern E) :
    ∑ i, ∑ j, pinnedTable ν S F z i j = weight ν z := by
  unfold pinnedTable
  simp_rw [sum_inter_cylinder ν F ((measurableSet_cylinder _).inter (measurableSet_cylinder z))]
  simp_rw [Set.inter_comm _ (cylinder z)]
  exact sum_inter_cylinder ν S (measurableSet_cylinder z)

theorem table_row (ν : ProbabilityMeasure (ι → Bool)) (S F E : Finset ι) (x : ι → Bool) :
    ∑ j, pinnedTable ν S F (readPattern E x) (readPattern S x) j = mass ν (S ∪ E) x := by
  unfold pinnedTable mass weight
  rw [sum_inter_cylinder ν F ((measurableSet_cylinder _).inter (measurableSet_cylinder _)),
    cylinder_union]

theorem table_column (ν : ProbabilityMeasure (ι → Bool)) (S F E : Finset ι) (x : ι → Bool) :
    ∑ i, pinnedTable ν S F (readPattern E x) i (readPattern F x) = mass ν (E ∪ F) x := by
  unfold pinnedTable mass weight
  simp_rw [Set.inter_assoc, Set.inter_comm _ (cylinder (readPattern E x) ∩ cylinder (readPattern F x))]
  rw [sum_inter_cylinder ν S ((measurableSet_cylinder _).inter (measurableSet_cylinder _)),
    cylinder_union]

theorem table_entry (ν : ProbabilityMeasure (ι → Bool)) (S F E : Finset ι) (x : ι → Bool) :
    pinnedTable ν S F (readPattern E x) (readPattern S x) (readPattern F x) =
      mass ν (S ∪ (E ∪ F)) x := by
  rw [mass, weight, cylinder_union, cylinder_union, pinnedTable, Set.inter_assoc]

theorem ratio_of_table (hp : Positive ν) (x : ι → Bool)
    (h : CrossRatioBound (pinnedTable ν S F (readPattern E x)) C) :
    1 ≤ C * ratio ν S E F x ∧ ratio ν S E F x ≤ C := by
  have he := table_inequalities h (readPattern S x) (readPattern F x)
  rw [table_row, table_column, table_total, table_entry] at he
  rw [ratio_eq, ← mul_div_assoc, le_div_iff₀ (mul_pos (mass_pos hp _ _) (mass_pos hp _ _)),
    one_mul, div_le_iff₀ (mul_pos (mass_pos hp _ _) (mass_pos hp _ _))]
  exact he

end UniqueCFT.StripWindow.Likelihood
end
