module

public import StressTensor.Ward.Jet

/-! Quantitative pointwise bounds and parity of the terms discarded
after the affine approximation. One constant works at every center and
mesh. The estimates use the physical offset and the lattice velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The variation changes sign under central inversion when its velocity
is even and its scalar part is odd. -/
def InversionOdd (o : Site) (u : Variation) : Prop :=
  (∀ y, u.1 (o - y) = u.1 (o + y)) ∧ (∀ y, u.2 (o - y) = -u.2 (o + y))

/-- The derivative of a vector is measured in physical rather than
lattice units. The scalar variation has one less power of the offset. -/
def OrderBound (n : ℕ) (C a : ℝ) (o : Site) (u : Variation) : Prop :=
  (∀ x i, |u.1 x i| ≤ C * ‖offset a o x‖ ^ (n + 1) / a) ∧
  (∀ x, |u.2 x| ≤ C * ‖offset a o x‖ ^ n)

theorem offset_sub (a : ℝ) (o y : Site) : offset a o (o-y) = -offset a o (o+y) := by
  ext i
  simp only [offset, latticePoint, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Int.cast_sub, Int.cast_add]
  ring

theorem quadratic_odd (a w : ℝ) (v : Fin 3 → RealTest) (o : Site) :
    InversionOdd o (quadratic a w v o) := by
  constructor
  · intro y
    ext i
    simp only [quadratic, offset_sub, coefficient_neg]
    norm_num
  · intro y
    simp only [quadratic, offset_sub, map_neg, mul_neg]

/-- A size independent of lattice spacing, label, and report window. -/
def size (v : Fin 3 → RealTest) (w : ℝ) (n : ℕ) : ℝ :=
  (∑ i, SchwartzMap.seminorm ℝ 0 (n+1) (v i)) +
    |w / 3| * SchwartzMap.seminorm ℝ 0 n (divergence v)

theorem size_component (v : Fin 3 → RealTest) (w : ℝ) (n : ℕ) (i : Fin 3) :
    SchwartzMap.seminorm ℝ 0 (n+1) (v i) ≤ size v w n := by
  refine le_trans (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 (n+1) (v j))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ i)) ?_
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (apply_nonneg _ _))

theorem size_divergence (v : Fin 3 → RealTest) (w : ℝ) (n : ℕ) :
    |w / 3| * SchwartzMap.seminorm ℝ 0 n (divergence v) ≤ size v w n :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)

theorem size_nonneg (v : Fin 3 → RealTest) (w : ℝ) (n : ℕ) : 0 ≤ size v w n :=
  (apply_nonneg _ _).trans (size_component v w n 0)

variable {a : ℝ} (ha : 0 < a) (w : ℝ) (v : Fin 3 → RealTest) (o : Site)
include ha

theorem quadratic_bound : OrderBound 1 (size v w 1) a o (quadratic a w v o) := by
  constructor
  · intro x i
    simp only [quadratic, abs_div, abs_of_pos ha, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    apply div_le_div_of_nonneg_right _ ha.le
    refine (div_le_self (abs_nonneg _) one_le_two).trans ?_
    exact (coefficient_bound _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (size_component v w 1 i) (by positivity))
  · intro x
    simp only [quadratic, abs_mul]
    have h := coefficient_bound (divergence v) (latticePoint a o) (offset a o x) 1
    rw [coefficient, iteratedFDeriv_one_apply] at h
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_divergence v w 1) (by positivity)

theorem remainder_bound : OrderBound 2 (size v w 2) a o (remainder a w v o) := by
  have he (x : Site) : latticePoint a o + offset a o x = latticePoint a x := add_sub_cancel _ _
  constructor
  · intro x i
    have h := second_bound (v i) (latticePoint a o) (offset a o x)
    rw [he] at h
    simp only [remainder, abs_div, abs_of_pos ha]
    apply div_le_div_of_nonneg_right _ ha.le
    refine h.trans ((div_le_self
      (mul_nonneg (apply_nonneg _ _) (by positivity)) one_le_two).trans ?_)
    exact mul_le_mul_of_nonneg_right (size_component v w 2 i) (by positivity)
  · intro x
    have h := first_bound (divergence v) (latticePoint a o) (offset a o x)
    rw [he] at h
    simp only [remainder, abs_mul]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_divergence v w 2) (by positivity)

end StressTensor.Ward
end
