module

public import UniqueCFT.Entropy.Kosaki.Definition
public import UniqueCFT.Entropy.Kosaki.Sylvester
public import UniqueCFT.Entropy.Kosaki.Norm
import Mathlib.Tactic.Ring

/-! The stationary equation, exact loss of a test and a bounded maximizer.
The two mixed spectral bases are those used by the entropy proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix SSA
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ χ X : Matrix ι ι ℝ} {t K : ℝ}

theorem objective_eq_sum (D : Resolution ρ) (E : Resolution χ) (t : ℝ)
    (X : Matrix ι ι ℝ) :
    objective ρ χ t X = ∑ i, ∑ j, (2 * (D.val j * D.overlap E i j) * D.coordinates E X i j -
      (E.val i + t * D.val j) * D.coordinates E X i j ^ 2) := by
  rw [objective, D.trace_linear E, D.trace_domain E, D.trace_range E]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Completion of squares in the two eigenbases. -/
theorem objective_gap (D : Resolution ρ) (E : Resolution χ)
    (he : χ * X + t • (X * ρ) = ρ) (Y : Matrix ι ι ℝ) :
    objective ρ χ t X - objective ρ χ t Y =
      ∑ i, ∑ j, (E.val i + t * D.val j) *
        (D.coordinates E Y i j - D.coordinates E X i j) ^ 2 := by
  rw [objective_eq_sum D E, objective_eq_sum D E]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (sylvester_iff D E t X).mp he i j]
  ring

theorem objective_eq_trace (D : Resolution ρ) (E : Resolution χ)
    (he : χ * X + t • (X * ρ) = ρ) : objective ρ χ t X = (ρ * X).trace := by
  rw [objective_eq_sum D E, D.trace_linear E]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (D.val j), ← (sylvester_iff D E t X).mp he i j]
  ring

theorem objective_le_of_sylvester (D : Resolution ρ) (E : Resolution χ) (ht : 0 < t)
    (he : χ * X + t • (X * ρ) = ρ) (Y : Matrix ι ι ℝ) :
    objective ρ χ t Y ≤ objective ρ χ t X := by
  rw [← sub_nonneg, objective_gap D E he]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (E.nonneg i) (mul_nonneg ht.le (D.nonneg j))) (sq_nonneg _)

theorem objective_eq_value (D : Resolution ρ) (E : Resolution χ) (ht : 0 < t)
    (he : χ * X + t • (X * ρ) = ρ) : objective ρ χ t X = value ρ χ t := by
  have hu := objective_le_of_sylvester D E ht he
  exact le_antisymm (le_ciSup ⟨_, Set.forall_mem_range.mpr hu⟩ X) (ciSup_le hu)

theorem objective_le_value (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef) (ht : 0 < t)
    (Y : Matrix ι ι ℝ) : objective ρ χ t Y ≤ value ρ χ t := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral hχ
  obtain ⟨X, he, _⟩ := exists_supported_solution D E ht
  rw [← objective_eq_value D E ht he]
  exact objective_le_of_sylvester D E ht he Y

/-- One exact maximizer has an operator norm bound independent of dimension. -/
theorem exists_bounded_optimizer (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hK : 0 ≤ K) (hdom : ρ ≤ K • χ) (ht : 0 < t) :
    ∃ X : Matrix ι ι ℝ, χ * X + t • (X * ρ) = ρ ∧
      objective ρ χ t X = value ρ χ t ∧ ‖X‖ ≤ Real.sqrt K / (2 * Real.sqrt t) := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral hχ
  obtain ⟨X, he, hker, _⟩ := exists_supported_solution D E ht
  exact ⟨X, he, objective_eq_value D E ht he,
    norm_le_of_sylvester hρ hχ hK hdom ht he hker⟩

/-- The closed expression for the optimum includes all zero modes with
their zero weight, using the real division convention. -/
theorem value_eq_sum (D : Resolution ρ) (E : Resolution χ) (ht : 0 < t) :
    value ρ χ t = ∑ i, ∑ j, D.weight E i j * D.val j / (E.val i + t * D.val j) := by
  obtain ⟨X, he, _, hX⟩ := exists_supported_solution D E ht
  rw [← objective_eq_value D E ht he, objective_eq_trace D E he, D.trace_linear E]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hX, Resolution.weight]
  ring

end UniqueCFT.Entropy.Kosaki
end
