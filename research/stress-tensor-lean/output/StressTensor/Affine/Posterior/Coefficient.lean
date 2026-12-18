module

public import StressTensor.Affine.Posterior.Dual
public import StressTensor.Affine.Norm.Moment

/-! The tilted first-moment estimate controls the full square of the
sum of squares, with no independence assumption between its entries. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory StressTensor.Affine.Norm

variable {Ω I Y : Type*} [Fintype Ω] [Fintype I] [MeasurableSpace Y]
  {ρ : Measure Y} [IsProbabilityMeasure ρ] {p : Y → Ω → ℝ}
  {S V : Ω → EuclideanSpace ℝ I} {C : ℝ}

theorem coefficient_of_tilt (mp : ∀ i, Measurable (fun y => p y i))
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hC : 0 ≤ C)
    (h : ∀ μ : Measure Y, IsProbabilityMeasure μ → Tilt μ ρ → ∀ n : ℕ,
      (∫ y, ∑ t : Fin n → I, tangentMoment (p y) S V n t ^ 2 ∂μ) ≤
        C * n.factorial * (1 / 16 : ℝ) ^ n) :
    CoefficientBound ρ p S V C := by
  let R := ∑ i, ∑ j, (|S i j| + |V i j|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hb (i : Ω) (j : I) : |S i j| + |V i j| ≤ R :=
    (Finset.single_le_sum (f := fun j => |S i j| + |V i j|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (|S i j| + |V i j|))
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
  intro n
  refine dual_square_sharp ?_ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨∑ _ : Fin n → I, ((2 * R) ^ n) ^ 2, ?_⟩ (by positivity) (fun μ hμ ht => h μ hμ ht n)
  · exact Finset.measurable_fun_sum _ fun _ _ =>
      (Finset.measurable_fun_sum _ fun i _ => (mp i).mul_const _).pow_const 2
  · intro y
    refine Finset.sum_le_sum fun t _ => sq_le_sq.mpr ?_
    exact (tangentMoment_le (p y) S V (hp y) (h1 y) hR
      (fun i j => (le_add_of_nonneg_right (abs_nonneg _)).trans (hb i j))
      (fun i j => (le_add_of_nonneg_left (abs_nonneg _)).trans (hb i j))
      n t).trans (le_abs_self _)

end StressTensor.Affine.Posterior
end
