module

public import IsingI.Harnack.Point
import Mathlib.Algebra.QuadraticDiscriminant

/-! A two-terminal estimate on any ferromagnetic network, also for zero
upper bounds on either terminal leg. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open IsingI.Barrier

private theorem optimize {q A B X : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ t : ℝ, 0 ≤ t → ∃ m : ℝ, 2 * t * X + q * m ^ 2 ≤ 2 * (m * A) + 2 * t * (m * B)) :
    q * X ≤ 2 * A * B := by
  by_contra! h
  have hp : 0 < q * X := lt_of_le_of_lt (by positivity) h
  have hpoly (t : ℝ) :
      0 ≤ B^2 * (t*t) + (2 * A * B - 2 * q * X) * t + A^2 := by
    rcases le_total 0 t with ht | ht
    · obtain ⟨m, hm⟩ := hr t ht
      linarith only [mul_le_mul_of_nonneg_left hm hq.le, sq_nonneg (q*m - (A+t*B))]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg ht hp.le, sq_nonneg (A + t*B)]
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  linarith only [hd, mul_pos (sub_pos.mpr h) hp]

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {F : Set V}

/-- Upper bounds for both terminal legs divided by a lower bound on
the internal correlations of the separator. No geometric hypothesis
on the edges is needed, so this applies after wiring as well. -/
theorem split_bound (hr : Response V) (hJ : ∀ i j, 0 ≤ J i j) {a b : V}
    (_ha : a ∉ F) (_hb : b ∉ F)
    (hs : ∃ S : Set V, a ∈ S ∧ b ∉ S ∧
      ∀ x y, x ∈ S → y ∉ S → x ∉ F → y ∉ F → J x y = 0 ∧ J y x = 0)
    {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ i ∈ F, ∀ j ∈ F, q ≤ correlation J 0 i j)
    (hu : ∀ i ∈ F, correlation J 0 a i ≤ A)
    (hv : ∀ i ∈ F, correlation J 0 b i ≤ B) :
    q * correlation J 0 a b ≤ 2 * A * B := by
  apply optimize hq hA hB
  intro t ht
  obtain ⟨w, hw, hwF, he⟩ := point_response hr hJ hs ht
  refine ⟨∑ i, w i, ?_⟩
  have hq' : q * (∑ i, w i)^2 ≤ pair J w w := by
    rw [sq, Finset.sum_mul_sum, pair, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · rw [mul_comm q]
        exact mul_le_mul_of_nonneg_left (hl i hi j hj) (mul_nonneg (hw i) (hw j))
      · simp [hwF j hj]
    · simp [hwF i hi]
  have upper (x : V) (C : ℝ) (hC : ∀ i ∈ F, correlation J 0 x i ≤ C) :
      (∑ i, w i * correlation J 0 x i) ≤ (∑ i, w i) * C := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ F
    · exact mul_le_mul_of_nonneg_left (hC i hi) (hw i)
    · simp [hwF i hi]
  exact (add_le_add le_rfl hq').trans <| he.trans <| add_le_add
    (mul_le_mul_of_nonneg_left (upper a A hu) (by norm_num))
    (mul_le_mul_of_nonneg_left (upper b B hv) (by positivity))

end IsingI.Harnack
end
