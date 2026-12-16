module

public import UniqueCFT.Entropy.Planar.Matrix.Columns
import UniqueCFT.Geometry.Wedge.Translation

/-! Repeat a finite matrix on every block of a rearranged countable
matrix system. Strong convergence and membership in the original
algebra follow without summability of the operator norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableUnits

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {I : Type} [DecidableEq I]
    (d : CountableUnits S) (b : ℕ × I ≃ ℕ)

/-- The first n copies of a matrix entry. -/
def pieces (i j : I) (n : ℕ) : Op H :=
  ∑ k ∈ Finset.range n, d.e (b (k,i)) (b (k,j))

theorem pieces_column (i j t : I) (k : ℕ) :
    ∀ᶠ n in atTop, d.pieces b i j n * d.e (b (k,t)) (b (k,t)) =
      if j = t then d.e (b (k,i)) (b (k,t)) else 0 := by
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [pieces, Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hn)]
  · simp only [d.mul_unit, b.injective.eq_iff, Prod.mk.injEq, true_and]
  · intro l _ hl
    rw [d.mul_unit, ite_eq_right (fun he => hl (congrArg Prod.fst (b.injective he)))]

omit [DecidableEq I] in
theorem norm_pieces (i j : I) (n : ℕ) : ‖d.pieces b i j n‖ ≤ 1 :=
  d.norm_partial (f := fun k => b (k,i)) (g := fun k => b (k,j))
    (fun _ _ h => congrArg Prod.fst (b.injective h))
    (fun _ _ h => congrArg Prod.fst (b.injective h)) _

theorem exists_repeated (i j : I) :
    ∃ a : Op H, ∀ x, Tendsto (fun n => d.pieces b i j n x) atTop (𝓝 (a x)) := by
  apply d.strong_exists (d.norm_pieces b i j)
  intro z
  obtain ⟨⟨k,t⟩, rfl⟩ := b.surjective z
  exact ⟨_, d.pieces_column b i j t k⟩

/-- The unital amplification of a matrix entry on the rearranged basis. -/
def repeated (i j : I) : Op H := (d.exists_repeated b i j).choose

theorem pieces_tendsto (i j : I) (x : H) :
    Tendsto (fun n => d.pieces b i j n x) atTop (𝓝 (d.repeated b i j x)) :=
  (d.exists_repeated b i j).choose_spec x

theorem repeated_mem (i j : I) : d.repeated b i j ∈ S :=
  Geometry.Wedge.mem_of_strong (Eventually.of_forall fun _ => sum_mem fun _ _ => d.mem _ _)
    (d.pieces_tendsto b i j)

theorem repeated_column (i j t : I) (k l : ℕ) :
    d.repeated b i j * d.e (b (k,t)) l =
      if j = t then d.e (b (k,i)) l else 0 := by
  have he := d.strong_column (d.pieces_tendsto b i j) (d.pieces_column b i j t k)
  have hh := congrArg (fun a => a * d.e (b (k,t)) l) he
  by_cases h : j = t <;>
    simpa only [h, ite_true, ite_false, mul_assoc, d.mul_unit, zero_mul] using hh

theorem repeated_star (i j : I) : star (d.repeated b i j) = d.repeated b j i := by
  refine strong_star_of_pair (d.pieces_tendsto b i j) fun x => ?_
  simpa only [pieces, star_sum, d.star_unit] using d.pieces_tendsto b j i x

theorem repeated_mul (i j k l : I) :
    d.repeated b i j * d.repeated b k l = if j = k then d.repeated b i l else 0 := by
  apply d.ext
  intro z
  obtain ⟨⟨n,t⟩, rfl⟩ := b.surjective z
  by_cases h : j = k <;> by_cases ht : l = t <;>
    simp only [h, ht, ite_true, ite_false, mul_assoc, d.repeated_column, mul_zero, zero_mul]

theorem repeated_sum [Fintype I] : ∑ i, d.repeated b i i = 1 := by
  apply d.ext
  intro z
  obtain ⟨⟨n,t⟩, rfl⟩ := b.surjective z
  simp only [Finset.sum_mul, d.repeated_column, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, one_mul]

theorem repeated_commute {p : Op H} (h : ∀ i j, Commute p (d.e i j)) (i j : I) :
    Commute p (d.repeated b i j) := by
  apply d.ext
  intro z
  obtain ⟨⟨n,t⟩, rfl⟩ := b.surjective z
  rw [mul_assoc, mul_assoc, (h _ _).eq, ← mul_assoc (d.repeated b i j), d.repeated_column]
  split
  · exact (h _ _).eq
  · rw [mul_zero, zero_mul]

end UniqueCFT.Entropy.Planar.CountableUnits
end
