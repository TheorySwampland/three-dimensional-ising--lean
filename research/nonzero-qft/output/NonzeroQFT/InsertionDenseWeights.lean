module

public import NonzeroQFT.InsertionDensePartition
public import NonzeroQFT.InsertionDenseCollisionWords
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Coefficient and support bounds for products of finite probe partitions. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom Set

variable {m : FieldMirror} {n : ℕ} {f : Fin n → Probe m}
variable {K : Fin n → Set (Point 2)} {r : ℝ}

/-- A selection of one row from the probe partition in each coordinate. -/
abbrev PartitionChoice (p : ∀ j, ProbePartition (f j) (K j) r) :=
  ∀ j, Fin (p j).size

/-- The tuple of centers corresponding to a partition row selection. -/
def partitionCenter (p : ∀ j, ProbePartition (f j) (K j) r) (a : PartitionChoice p) :
    Config 2 n :=
  fun j => (p j).center (a j)

/-- The unit-mass probe tuple corresponding to a partition row selection. -/
def partitionProbes (p : ∀ j, ProbePartition (f j) (K j) r) (a : PartitionChoice p) :
    Fin n → Probe m :=
  fun j => (p j).bump (a j)

/-- The product of the partition weights and the values at the centers. -/
def partitionCoefficient (p : ∀ j, ProbePartition (f j) (K j) r) (a : PartitionChoice p) :
    ℂ :=
  ((∏ j, (f j).val ((p j).center (a j)) * (p j).weight (a j) : ℝ) : ℂ)

variable (p : ∀ j, ProbePartition (f j) (K j) r)

/-- Each selected probe is a unit bump at its corresponding selected center. -/
theorem partitionProbes_unitBump (a : PartitionChoice p) (j : Fin n) :
    IsUnitBumpAt (partitionProbes p a j).val (partitionCenter p a j) r :=
  (p j).unit_bump (a j)

private theorem norm_partitionCoefficient (a : PartitionChoice p) :
    ‖partitionCoefficient p a‖ =
      ∏ j, ‖(f j).val ((p j).center (a j))‖ * (p j).weight (a j) := by
  simp only [partitionCoefficient, Complex.norm_real, norm_prod, norm_mul]
  exact Finset.prod_congr rfl fun j _ => by
    rw [Real.norm_of_nonneg ((p j).weight_nonneg (a j))]

/-- The sum of the moduli of the sampled coefficients is bounded by the sup norms
of the probes and the volumes of their partition supports. -/
theorem sum_norm_partitionCoefficient_le :
    (∑ a : PartitionChoice p, ‖partitionCoefficient p a‖) ≤
      ∏ j, ‖(f j).val.toBoundedContinuousFunction‖ * (volume : Measure (Point 2)).real (K j) := by
  simp_rw [norm_partitionCoefficient p]
  rw [← Fintype.prod_sum (fun j a => ‖(f j).val ((p j).center a)‖ * (p j).weight a)]
  apply Finset.prod_le_prod₀
  · exact fun j _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (norm_nonneg _) ((p j).weight_nonneg a)
  · intro j _
    calc
      _ ≤ ∑ a, ‖(f j).val.toBoundedContinuousFunction‖ * (p j).weight a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          ((f j).val.toBoundedContinuousFunction.norm_coe_le_norm ((p j).center a))
          ((p j).weight_nonneg a)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (p j).sum_weight_le (norm_nonneg _)

/-- The coefficient of the complete tensor partition is the product of the
one-factor partition approximations. -/
theorem denseCoefficient_partition_eq_prod (x : Config 2 n) :
    denseCoefficient (partitionProbes p) (partitionCoefficient p) x =
      ((∏ j, ∑ a, (p j).weight a * ((p j).bump a).val (x j) *
        (f j).val ((p j).center a) : ℝ) : ℂ) := by
  rw [Fintype.prod_sum, Complex.ofReal_sum, denseCoefficient]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [partitionCoefficient, partitionProbes, Complex.ofReal_prod, Complex.ofReal_mul,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- A coefficient family dominated by the sampled weights is uniformly bounded
pointwise by the product of the sup norms of the probes. -/
theorem norm_denseCoefficient_partition_le
    (c : PartitionChoice p → ℂ) (hc : ∀ a, ‖c a‖ ≤ ‖partitionCoefficient p a‖)
    (x : Config 2 n) :
    ‖denseCoefficient (partitionProbes p) c x‖ ≤
      ∏ j, ‖(f j).val.toBoundedContinuousFunction‖ := by
  unfold denseCoefficient
  calc
    _ ≤ ∑ a, ‖c a * ∏ j, ((partitionProbes p a j).val (x j) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a : PartitionChoice p, ∏ j, ‖(f j).val.toBoundedContinuousFunction‖ *
          ((p j).weight (a j) * ((p j).bump (a j)).val (x j)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, norm_prod]
      refine (mul_le_mul_of_nonneg_right (hc a) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
      rw [norm_partitionCoefficient, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · exact fun j _ => mul_nonneg
          (mul_nonneg (norm_nonneg _) ((p j).weight_nonneg (a j))) (norm_nonneg _)
      · intro j _
        rw [partitionProbes, Complex.norm_real,
          Real.norm_of_nonneg (((p j).unit_bump (a j)).nonneg (x j)), mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((f j).val.toBoundedContinuousFunction.norm_coe_le_norm ((p j).center (a j)))
          (mul_nonneg ((p j).weight_nonneg (a j)) (((p j).unit_bump (a j)).nonneg (x j)))
    _ ≤ _ := by
      rw [← Fintype.prod_sum (fun j a => ‖(f j).val.toBoundedContinuousFunction‖ *
        ((p j).weight a * ((p j).bump a).val (x j)))]
      apply Finset.prod_le_prod₀
      · exact fun j _ => Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
          (mul_nonneg ((p j).weight_nonneg a) (((p j).unit_bump a).nonneg (x j)))
      · intro j _
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (norm_nonneg _) ((p j).sum_le_one (x j))

/-- Restricting the sum to any selection of partition rows preserves the uniform
pointwise bound. -/
theorem norm_denseCoefficient_partition_masked_le (keep : PartitionChoice p → Prop)
    [DecidablePred keep] (x : Config 2 n) :
    ‖denseCoefficient (partitionProbes p) (fun a => if keep a then partitionCoefficient p a else 0)
      x‖ ≤ ∏ j, ‖(f j).val.toBoundedContinuousFunction‖ := by
  apply norm_denseCoefficient_partition_le p _ _ x
  intro a
  by_cases ha : keep a <;> simp [ha]

/-- Every coefficient family vanishes outside the product of the partition
supports. -/
theorem denseCoefficient_partition_eq_zero_of_notMem
    (c : PartitionChoice p → ℂ) {x : Config 2 n} (hx : x ∉ Set.pi univ K) :
    denseCoefficient (partitionProbes p) c x = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ∉ K j := by
    simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hx
  apply Finset.sum_eq_zero
  intro a _
  have hzero : (partitionProbes p a j).val (x j) = 0 := by
    by_contra hs
    exact hj ((p j).bump_tsupport (a j) (subset_tsupport _ hs))
  rw [Finset.prod_eq_zero (Finset.mem_univ j)
    (show ((partitionProbes p a j).val (x j) : ℂ) = 0 by rw [hzero, Complex.ofReal_zero]), mul_zero]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
