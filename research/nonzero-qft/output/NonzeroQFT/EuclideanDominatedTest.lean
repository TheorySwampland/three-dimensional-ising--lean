module

public import NonzeroQFT.OSGrowth

/-! Uniform cutoff bounds for tests dominated by a fixed Schwartz envelope. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom

/-- A fixed Schwartz envelope controls all dominated tests with one constant on sufficiently
late cutoffs. -/
theorem WeightedCorrelationGrowth.exists_eventually_norm_cutoffJointMoment_le_of_domination
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hw : WeightedCorrelationGrowth ν p a) (ha : ∀ j, 0 < a j)
    {n : ℕ} (hn : 0 < n) (H : Test 2 n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (F : Test 2 n) (ε : ℝ),
      0 ≤ ε → (∀ x, ‖F x‖ ≤ ε * ‖H x‖) → ‖cutoffJointMoment ν p (a j) n F‖ ≤ ε * C := by
  obtain ⟨s, D, _, hD, hbound⟩ := hw
  let G := growthSeminorm (n * s) H
  let B := D ^ n * Real.sqrt (n.factorial : ℝ)
  have hG : 0 ≤ G := le_trans (by positivity) (weighted_norm_le_growthSeminorm (n * s) H 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * G, mul_nonneg hB hG, ?_⟩
  filter_upwards [hbound n hn] with j hj
  intro F ε hε hFH
  let X (z : Fin n → Site) := fun i => latticePoint (a j) (z i)
  let c (z : Fin n → Site) := cutoffSpinCorrelation ν p (a j) z
  let w (z : Fin n → Site) := ∏ i, insertionDecay s (X z i)
  have hterm (z : Fin n → Site) : ‖(c z : ℂ) * F (X z)‖ ≤ (‖c z‖ * w z) * (ε * G) := by
    rw [norm_mul, Complex.norm_real]
    have henv : ‖H (X z)‖ ≤ G * w z := norm_le_growthSeminorm_mul_prod_decay s H _
    calc
      ‖c z‖ * ‖F (X z)‖ ≤ ‖c z‖ * (ε * (G * w z)) :=
        mul_le_mul_of_nonneg_left ((hFH (X z)).trans (mul_le_mul_of_nonneg_left henv hε))
          (norm_nonneg _)
      _ = _ := by ring
  have hsum := (hasSum_cutoffSpinCorrelation ν p (a j) F
    (summable_norm_joint_latticePoint (ha j) n F)).norm
  apply le_of_tendsto hsum (Eventually.of_forall fun A => ?_)
  calc
    ‖∑ z ∈ A, (c z : ℂ) * F (X z)‖ ≤ ∑ z ∈ A, (‖c z‖ * w z) * (ε * G) :=
      norm_sum_le_of_le _ fun z _ => hterm z
    _ = (∑ z ∈ A, ‖c z‖ * w z) * (ε * G) := by rw [Finset.sum_mul]
    _ ≤ B * (ε * G) := mul_le_mul_of_nonneg_right (hj A) (mul_nonneg hε hG)
    _ = ε * (B * G) := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
