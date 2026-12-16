module

public import UniqueCFT.Lattice.Report.Choice
public import UniqueCFT.Lattice.Transfer.Odds
public import UniqueCFT.Analysis.OddsDensity
public import UniqueCFT.Lattice.PlaneEnergy
import Mathlib.Algebra.BigOperators.Field

/-! Microscopic input tables of the critical free state. All patterns on
a fixed finite set have positive mass. At a fixed aspect ratio the true
density relative to the independent marginals has a uniform upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder measurableSet_cylinder)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius eventually_subset_box)
open scoped Classical

variable {s t : Finset Site} {n : ℕ}

private def exchange (n : ℕ) (a b : Pattern s) : Equiv.Perm (BoxConfig n) :=
  let F := fun (σ : BoxConfig n) (i : ↥(box n)) =>
    if hi : i.val ∈ s then if a ⟨i.val, hi⟩ = b ⟨i.val, hi⟩ then σ i else !(σ i) else σ i
  Function.Involutive.toPerm F (by
    intro σ
    funext i
    unfold F
    split_ifs <;> simp)

private theorem exchange_apply (a b : Pattern s) (σ : BoxConfig n) (i : ↥(box n)) :
    exchange n a b σ i =
      if hi : i.val ∈ s then if a ⟨i.val, hi⟩ = b ⟨i.val, hi⟩ then σ i else !(σ i)
      else σ i := rfl

private theorem exchange_outside (a b : Pattern s) (σ : BoxConfig n)
    (i : ↥(box n)) (hi : i.val ∉ s) : σ i = exchange n a b σ i := by
  simp [exchange_apply, hi]

private theorem exchange_pattern (hs : s ⊆ box n) (a b : Pattern s) (σ : BoxConfig n)
    (ha : Transfer.bulkRead σ ∈ cylinder a) :
    Transfer.bulkRead (exchange n a b σ) ∈ cylinder b := by
  change readPattern s _ = b
  funext i
  have hx : Transfer.bulkRead σ i.val = a i := congrFun ha i
  rw [Transfer.bulkRead_of_mem _ (hs i.property)] at hx
  rw [readPattern, Transfer.bulkRead_of_mem _ (hs i.property)]
  simp only [exchange_apply, dite_eq_left i.property, hx]
  cases a i <;> cases b i <;> decide

/-- Changing any fixed finite pattern has a finite cost uniform in
the size of the outer free box. -/
theorem pattern_compare (ν : CriticalState) (a b : Pattern s) :
    ν.val.toMeasure.real (cylinder a) ≤
      Real.exp (criticalBeta * ((incidentOrigins s).card * 6)) *
        ν.val.toMeasure.real (cylinder b) := by
  apply le_of_tendsto_of_tendsto
    (Transfer.tendsto_eventProb ν (Transfer.cylinder_local a) (measurableSet_cylinder a))
    ((Transfer.tendsto_eventProb ν (Transfer.cylinder_local b) (measurableSet_cylinder b)).const_mul _)
  filter_upwards [eventually_subset_box s] with n hn
  rw [Transfer.eventProb_eq, Transfer.eventProb_eq, boxExpectation, boxExpectation, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (freeBoxPartition_pos n).le
  conv_rhs => rw [← Equiv.sum_comp (exchange n a b), Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h : Transfer.bulkRead σ ∈ cylinder a
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (exchange_pattern hn a b σ h),
      Pi.one_apply, Pi.one_apply, one_mul, one_mul]
    exact freeBoxWeight_le_of_eq_outside (exchange_outside a b σ)
  · rw [Set.indicator_of_notMem h, zero_mul]
    apply mul_nonneg (Real.exp_pos _).le
    apply mul_nonneg _ (freeBoxWeight_pos _).le
    rw [Set.indicator_apply]
    split <;> simp

theorem pattern_positive (ν : CriticalState) (a : Pattern s) :
    0 < ν.val.toMeasure.real (cylinder a) := by
  apply lt_of_le_of_ne measureReal_nonneg
  intro hz
  have h : ∀ b : Pattern s, ν.val.toMeasure.real (cylinder b) = 0 := by
    intro b
    have hb := pattern_compare ν b a
    rw [← hz, mul_zero] at hb
    exact le_antisymm hb measureReal_nonneg
  have hsum := Entropy.Transfer.sum_pattern ν.val s
  simp only [h, Finset.sum_const_zero, zero_ne_one] at hsum

/-- Actual finite spin marginal, including all binary records. -/
def microscopic (ν : CriticalState) (s : Finset Site) : Law (Pattern s) where
  mass a := ν.val.toMeasure.real (cylinder a)
  positive := pattern_positive ν
  total := Entropy.Transfer.sum_pattern ν.val s

/-- True spin density in the product of the two unconditioned marginals. -/
def kernel (ν : CriticalState) (s t : Finset Site) (z : Pattern s × Pattern t) : ℝ :=
  Entropy.Transfer.pair ν.val s t z.1 z.2 /
    ((microscopic ν s).mass z.1 * (microscopic ν t).mass z.2)

theorem kernel_weighted (ν : CriticalState) (s t : Finset Site) :
    weighted (microscopic ν s) (microscopic ν t) (kernel ν s t) =
      Entropy.Transfer.pair ν.val s t := by
  funext x y
  exact mul_div_cancel₀ _ (mul_pos (pattern_positive ν x) (pattern_positive ν y)).ne'

theorem stochastic_kernel (ν : CriticalState) (s t : Finset Site) :
    StochasticRows (microscopic ν t) (kernel ν s t) := by
  refine ⟨fun z => div_nonneg (Entropy.Transfer.pair_nonneg _ _ _)
    (mul_pos (pattern_positive ν z.1) (pattern_positive ν z.2)).le, ?_⟩
  intro x
  have hp := (microscopic ν s).positive x
  apply mul_left_cancel₀ hp.ne'
  rw [Law.mean, Finset.mul_sum, mul_one]
  refine Eq.trans ?_ (Entropy.Transfer.row_pair ν.val t x)
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc]
  exact congrFun (congrFun (kernel_weighted ν s t) x) y

theorem kernel_le_of_odds (ν : CriticalState) {C : ℝ}
    (h : Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val s t) C) (z : Pattern s × Pattern t) :
    |kernel ν s t z| ≤ C := by
  rw [abs_of_nonneg ((stochastic_kernel ν s t).nonneg z), kernel]
  apply (div_le_iff₀ (mul_pos (pattern_positive ν z.1) (pattern_positive ν z.2))).mpr
  have hle := h.entry_upper z.1 z.2
  rw [Entropy.Transfer.sum_pair, mul_one] at hle
  exact hle.trans_eq (congrArg (C * ·) (congrArg₂ (· * ·)
    (Entropy.Transfer.row_pair ν.val t z.1) (Entropy.Transfer.col_pair ν.val s z.2)))

/-- The same constant works at all sufficiently large radii and for
every finite exterior record at the prescribed separation. -/
theorem exists_kernel_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ s t : Finset Site,
      (∀ i ∈ s, latticeRadius (i - o) ≤ k * R) →
      (∀ i ∈ s, ∀ j ∈ t, R ≤ latticeRadius (j - i)) →
      ∀ z, |kernel ν s t z| ≤ C := by
  obtain ⟨b, C, hb, hC, h⟩ := Transfer.exists_pair_odds ν k hk
  exact ⟨b, C, hb, hC, fun o R hR s t hs ht =>
    kernel_le_of_odds ν (h o R hR s t hs ht)⟩

end UniqueCFT.Report
end
