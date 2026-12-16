module

public import UniqueCFT.Lattice.Sharp.Increment
public import UniqueCFT.Lattice.Overlap.Scale
import IsingI.Harnack.Cut

/-!
# A square-summable modulus for nearby covariance rows

The sites can be an arbitrary subset of a lattice region. A bubble
controls all contact terms, while away from the diagonal it suffices to
use the one-coordinate reflection estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Record (bubble)
open IsingI.Harnack (radius_triangle)

variable (ν : CriticalState) {ι : Type*} [Fintype ι]
    (x : ι → Site) (hx : Function.Injective x)

include hx

theorem near_row (i : ι) (d : ℕ) :
    (∑ j, if latticeRadius (x j - x i) ≤ d then spinCorrelation ν (x j - x i)^2 else 0) ≤
      bubble ν d := by
  classical
  let f (j : ι) := x j - x i
  have hf : Function.Injective f := fun j k he => hx (sub_left_inj.mp he)
  rw [← Finset.sum_filter]
  change (∑ j ∈ Finset.univ.filter (fun j => latticeRadius (f j) ≤ d),
    spinCorrelation ν (f j)^2) ≤ _
  rw [← Finset.sum_image (f := fun z => spinCorrelation ν z ^ 2) hf.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  exact mem_box_iff_latticeRadius_le.mpr (Finset.mem_filter.mp hj).2

/-- The microscopic radius r of a cell may be zero. The cutoff m
separates the diagonal region from the region of smooth variation. -/
theorem row_split {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) {i k : ι}
    (hik : latticeRadius (x i - x k) ≤ r) :
    (∑ j, (spinCorrelation ν (x j - x i) - spinCorrelation ν (x j - x k))^2) ≤
      2 * bubble ν (9 * m) + (Fintype.card ι : ℝ) *
        (12 * (r : ℝ) * axialCorrelation ν m ^ 2 / m) := by
  let B (l j : ι) := if latticeRadius (x j - x l) ≤ 9 * m then
    spinCorrelation ν (x j - x l)^2 else 0
  let C := 12 * (r : ℝ) * axialCorrelation ν m ^ 2 / m
  have hn (l j : ι) : 0 ≤ B l j := by unfold B; split <;> positivity
  have h (j : ι) :
      (spinCorrelation ν (x j - x i) - spinCorrelation ν (x j - x k))^2 ≤ B i j + B k j + C := by
    by_cases hj : 8 * m ≤ latticeRadius (x j - x i)
    · refine le_add_of_nonneg_of_le (add_nonneg (hn _ _) (hn _ _)) ?_
      apply (le_div_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))).mpr
      rw [mul_comm]
      exact correlation_increment ν hj hr (by rwa [sub_sub_sub_cancel_left])
    · have hk := radius_triangle (x j) (x i) (x k)
      have hc : 0 ≤ C := by unfold C; positivity
      rw [show B i j = spinCorrelation ν (x j - x i)^2 from ite_eq_left (by omega),
        show B k j = spinCorrelation ν (x j - x k)^2 from ite_eq_left (by omega)]
      linarith only [hc, mul_nonneg (ν.spinCorrelation_nonneg (x j - x i))
        (ν.spinCorrelation_nonneg (x j - x k))]
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, two_mul]
  exact add_le_add (add_le_add (near_row ν x hx i _) (near_row ν x hx k _)) le_rfl

end UniqueCFT.Sharp

end
