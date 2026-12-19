module

public import StressTensor.IsingIII.Collision.Pullback.Linear
import StressTensor.IsingIII.Collision.Even.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Only the two coordinates retained by the complex null vector enter
the contraction. Both placements thus give the same scale factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Pullback

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder (jet)
open scoped ContDiff Topology

variable {m : ℕ} {x : Space} {b : Bool} {t : ℝ}

private def mask (d : Fin 3 → Space) (i : Fin 3) : Space := if i = 2 then 0 else d i

private theorem jet_mask (m : ℕ) (f : Space → ℝ) (d : Fin 3 → Space) (x : Space) :
    jet m f (mask d) null x = jet m f d null x := by
  unfold jet
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : ∃ i, I i = 2
  · obtain ⟨i, hi⟩ := h
    have hp : (∏ s, null (I s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hi]
        rfl)
    rw [hp, zero_mul, zero_mul]
  have he (i : Fin m) : mask d (I i) = d (I i) := ite_eq_right fun hi => h ⟨i, hi⟩
  simp only [he]

/-- The factor `(2*t)^m` is common to all four original slots, for either
choice of reflection and any real normalization. -/
theorem jet_place {f : Space → ℝ} (hf : ContDiffAt ℝ m f (place b t x))
    (c : ℝ) (j : Fin 4) :
    jet m (fun y => c * f (place b t y)) (direction t j) null x =
      (c : ℂ) * ((2 * t : ℝ) : ℂ) ^ m * jet m f (axis j) null (place b t x) := by
  rw [← jet_mask, ← jet_mask m f]
  refine EvenOrder.jet_pullback m (placement b t) null (c := c) (r := 2 * t)
    hf EventuallyEq.rfl ?_
  intro i
  by_cases hi : i = 2
  · simp [mask, hi]
  simpa only [mask, ite_eq_right hi] using placement_direction b t j hi

theorem charge_sub {f g : Space → ℝ} (hf : ContDiffAt ℝ m f x)
    (hg : ContDiffAt ℝ m g x) (t : ℝ) :
    charge m t (fun y => f y - g y) x = charge m t f x - charge m t g x := by
  simp only [charge, jet, fun_iteratedFDeriv_sub_apply hf hg, sub_apply, Complex.ofReal_sub,
    mul_sub, Finset.sum_sub_distrib]

/-- A vanishing magnetic charge pulls back separately along each approach
to the collision. Neither the order nor the scale requires a sign condition. -/
theorem charge_place {K : CorrelationKernel} (hf : ContDiffAt ℝ m (K 4) (place b t x))
    (hi : Function.Injective (place b t x)) (hv : Vanishes m K) (c : ℝ) :
    charge m t (fun y => c * K 4 (place b t y)) x = 0 := by
  have he : ∑ j, jet m (K 4) (axis j) null (place b t x) = 0 :=
    hv 4 _ hi null null_sq
  simp only [charge, jet_place hf, ← Finset.mul_sum, he, mul_zero]

end StressTensor.IsingIII.Collision.Pullback
end
