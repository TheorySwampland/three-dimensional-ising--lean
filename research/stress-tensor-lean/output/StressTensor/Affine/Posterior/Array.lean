module

public import StressTensor.Affine.Posterior.Dose
public import StressTensor.Local.Screen.Array
import IsingI.Harnack.Cut

/-! The test signal is kept in the original report space even when
its sensor vanishes on most of the lattice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation UniqueCFT.Overlap UniqueCFT.Observation.Gibbs
open Local.Screen
open IsingI.Harnack (radius_triangle radius_symm)
open scoped RealInnerProductSpace

variable (D : Finset Site) (a b w : Site → ℝ) (n : ℕ)

theorem range (r : ℝ) :
    InteractionRange (sensor D b n) (sensor D a n) r (2 * r) := by
  intro i j h k l hk hl
  rw [← touch D b a n (touches_of_inner hk), ← touch D b a n (touches_of_inner hl)]
  exact h

theorem sensor_le {q : ℝ} (h : ∀ i, b i ^ 2 ≤ q) (i : ↥(box n)) :
    ‖sensor D b n i‖ ^ 2 ≤ q := by
  by_cases hi : i.val ∈ D
  · rw [sensor_norm_sq D b n i hi]
    exact h i.val
  · rw [sensor, dite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (sq_nonneg _).trans (h i.val)

/-- Only these sites of the full box are used for the extra readout. -/
def active : Finset ↥(box n) := Finset.univ.filter fun i => w i.val ≠ 0

theorem diameter {x : Site} {L k : ℝ}
    (h : ∀ i, w i ≠ 0 → (latticeRadius (i - x) : ℝ) ≤ L * k)
    (i j : ↥(active w n)) :
    (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ 2 * L * k := by
  have e := radius_triangle j.val.val x i.val.val
  rw [radius_symm x i.val.val] at e
  apply ((Nat.cast_le (α := ℝ)).mpr e).trans
  rw [Nat.cast_add, mul_assoc, two_mul]
  exact add_le_add (h _ (Finset.mem_filter.mp j.property).2)
    (h _ (Finset.mem_filter.mp i.property).2)

def testArray (i : ↥(active w n)) : Space D := sensor D w n i.val

theorem extended (i : ↥(box n)) :
    extendDirection (testArray D w n) i = sensor D w n i := by
  by_cases hi : i ∈ active w n
  · exact extendDirection_apply _ (⟨i, hi⟩ : ↥(active w n))
  · have hw : w i.val = 0 := by
      simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
    rw [extendDirection, dite_eq_right hi]
    ext j
    simp only [sensor_apply, hw, ite_self]
    rfl

theorem test_signal :
    Signal.linear (testArray D w n) (spin Subtype.val) = inputSignal (sensor D w n) := by
  funext σ
  have h (i : ↥(box n)) (hi : i ∉ active w n) : sensor D w n i = 0 := by
    rw [← extended, extendDirection, dite_eq_right hi]
  apply ext_inner_left ℝ
  intro y
  exact (inner_restrict_signal (a := sensor D w n) (S := active w n)
    (b := y) (fun i hi => by rw [h i hi, inner_zero_right]) σ).symm

end StressTensor.Affine.Posterior
end
