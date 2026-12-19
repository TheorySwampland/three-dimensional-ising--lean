module

public import StressTensor.IsingIII.Fluctuation.Gibbs

/-! At a site with opposite neighbors in each direction, a flip exchanges
the contributions of the two incident bonds in that direction. This gives
an exact identity of free-box weights at every inverse temperature. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass extendBoxConfig eventually_subset_box)
open Fluctuation
open scoped Topology

variable {r : ℕ} {x : Site}

private theorem free_spin_toggle (σ : BoxConfig r) (hx : x ∈ box r) (y : Site) :
    localSpin .free (boxToggle {x} σ) y =
      if y = x then -localSpin .free σ y else localSpin .free σ y := by
  by_cases h : y = x
  · subst y
    cases he : σ ⟨x, hx⟩ <;> simp [localSpin, boxToggle, hx, he]
  simp [localSpin, boxToggle, h]

private theorem axis_swap (σ : BoxConfig r) (hx : x ∈ box r) {v : Site} (hv : v ≠ 0)
    (hm : x - v ∈ box r) (hb : localSpin .free σ (x - v) = -localSpin .free σ (x + v)) :
    (∑ y : ↥(box r), localSpin .free (boxToggle {x} σ) y *
      localSpin .free (boxToggle {x} σ) (y.val + v)) =
    ∑ y : ↥(box r), localSpin .free σ y * localSpin .free σ (y.val + v) := by
  let o : ↥(box r) := ⟨x, hx⟩
  let m : ↥(box r) := ⟨x - v, hm⟩
  have hxp : x + v ≠ x := add_ne_left.mpr hv
  have hxm : x - v ≠ x := sub_eq_self.not.mpr hv
  refine Fintype.sum_equiv (Equiv.swap o m) _ _ fun y => ?_
  by_cases ho : y = o
  · subst y
    rw [Equiv.swap_apply_left]
    simp only [o, m, free_spin_toggle σ hx, ite_true, hxp, ite_false, sub_add_cancel, hb]
    rw [neg_mul, neg_mul, mul_comm]
  by_cases hy : y = m
  · subst y
    rw [Equiv.swap_apply_right]
    simp only [o, m, free_spin_toggle σ hx, hxm, ite_false, sub_add_cancel, ite_true, hb]
    rw [neg_mul_neg, mul_comm]
  have h₁ : y.val ≠ x := fun he => ho (Subtype.ext he)
  have h₂ : y.val + v ≠ x := fun he => hy (Subtype.ext (eq_sub_iff_add_eq.mpr he))
  rw [Equiv.swap_apply_of_ne_of_ne ho hy]
  simp only [free_spin_toggle σ hx, h₁, h₂, ite_false]

private theorem free_weight_axes (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = Real.exp (β * ∑ i : Fin 3, ∑ y : ↥(box r),
      localSpin .free σ y * localSpin .free σ (y.val + Pi.single i 1)) := by
  have hz (y : Site) : (if y ∈ box r then 0 else localSpin .free σ y) = 0 := by
    by_cases hy : y ∈ box r <;> simp [hy, localSpin]
  simp only [weight, hz, add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A zero local field in each direction permits an exact single-site
flip under the finite Gibbs weight. -/
theorem weight_axis_balance (β : ℝ) (σ : BoxConfig r) (hx : x ∈ box r)
    (hm : ∀ i : Fin 3, x - Pi.single i 1 ∈ box r)
    (hb : ∀ i : Fin 3, localSpin .free σ (x - Pi.single i 1) =
      -localSpin .free σ (x + Pi.single i 1)) :
    weight β .free (boxToggle {x} σ) = weight β .free σ := by
  rw [free_weight_axes, free_weight_axes]
  refine congrArg (fun t : ℝ => Real.exp (β * t)) (Finset.sum_congr rfl fun i _ => ?_)
  have hv : (Pi.single i 1 : Site) ≠ 0 := by
    intro he
    have := congrFun he i
    simp at this
  exact axis_swap σ hx hv (hm i) (hb i)

end StressTensor.IsingIII.Score.Sparse
end
