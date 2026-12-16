module

public import UniqueCFT.Entropy.WordRow
import Mathlib.Tactic.Linarith

/-! A single vacuum row after diagonalizing the finite marginal.
Operators are unrestricted inside the join. Projecting onto the row
decreases the first quadratic penalty and preserves the second. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

/-- The variational objective for a single row. -/
def rowObjective (Ω : H) (i : Fin n) (t : ℝ) (X : H →L[ℂ] H) : ℝ :=
  2 * (inner ℂ (e.unit i i Ω) (X Ω)).re -
    (t * ‖X Ω‖ ^ 2 + e.spectrum.weights Ω i * ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2)

/-- Each row can be optimized independently. -/
def rowResolvent (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (t : ℝ) : ℝ :=
  ⨆ X : ↥(join F P), e.rowObjective Ω i t X.val

theorem rowObjective_upper (i : Fin n) (ht : 0 < t) (X : H →L[ℂ] H) :
    e.rowObjective Ω i t X ≤ ‖e.unit i i Ω‖ ^ 2 / t := by
  have hp : 0 ≤ e.spectrum.weights Ω i := (e.ray i).weight_nonneg Ω
  have hn := mul_nonneg hp (Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => sq_nonneg ‖star X (e.unit i j Ω)‖))
  have hi := (Complex.re_le_norm (inner ℂ (e.unit i i Ω) (X Ω))).trans
    (norm_inner_le_norm _ _)
  unfold rowObjective
  rw [le_div_iff₀ ht]
  nlinarith only [sq_nonneg (‖e.unit i i Ω‖ - t * ‖X Ω‖), mul_nonneg ht.le hn,
    mul_le_mul_of_nonneg_left hi ht.le]

theorem rowObjective_le (i : Fin n) (ht : 0 < t) {X : H →L[ℂ] H} (hx : X ∈ join F P) :
    e.rowObjective Ω i t X ≤ e.rowResolvent Ω P i t := by
  unfold rowResolvent
  refine le_ciSup (f := fun x : ↥(join F P) => e.rowObjective Ω i t x.val) ?_ ⟨X, hx⟩
  exact ⟨_, Set.forall_mem_range.mpr fun x => e.rowObjective_upper i ht x.val⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
