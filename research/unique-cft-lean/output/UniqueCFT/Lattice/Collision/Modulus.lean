module

public import UniqueCFT.Lattice.Collision.ModulusProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior modulus of the conditional magnetic kernel

The constants are chosen before the finite domain, the positions and
the exterior law. For separated positions, a common collection of
unobserved cubes gives a bound for the kernel and its oscillation.
Large displacements need only the two pointwise bounds.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QFTInfra.Foundation Overlap

private theorem cost_far {B w d : ℝ} (n : ℕ) (hB : 0 ≤ B) (hw : 0 < w)
    (hd : w / 256 ≤ d) :
    B + B ≤ ((1 + n + 512 / w) * B) * d := by
  have h : (2 : ℝ) ≤ (512 / w) * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    linarith
  have hd₀ := (show 0 ≤ w / 256 by positivity).trans hd
  calc
    _ = 2 * B := (two_mul _).symm
    _ ≤ (512 / w * d) * B := mul_le_mul_of_nonneg_right h hB
    _ ≤ ((1 + n + 512 / w) * d) * B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hd₀) hB
    _ = _ := by ring

/-- Fixed-separation estimates with one lattice-step error. These apply
to a finite exterior report through `LocalLaw.exterior`. -/
theorem modulus_exists (ν : CriticalState) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (D : Finset Site) (R : ℝ) (V : Set (Point 2)) (p : Test D),
      R₀ ≤ R → LocalLaw D R V p →
      (∀ x ∈ interior V n r, |weightedMoment p 1 (field ν D R) x| ≤ C) ∧
      (∀ x ∈ interior V n r, ∀ y ∈ interior V n r,
        |weightedMoment p 1 (field ν D R) x - weightedMoment p 1 (field ν D R) y| ≤
          C * (dist x y + 2 / R)) := by
  obtain ⟨c⟩ := interiorEstimate_exists ν
  let w := min r 1
  have hw : 0 < w := lt_min hr zero_lt_one
  have hwr : w ≤ r := min_le_left _ _
  have hw₁ : w ≤ 1 := min_le_right _ _
  let B := c.base w ^ n
  have hb : 0 < B := pow_pos (c.base_pos hw) _
  refine ⟨(1 + n + 512 / w) * B, 512 / w, by positivity, by positivity, ?_⟩
  intro D R V p hR hp
  have hf : 512 ≤ w * R := by rw [mul_comm]; exact (div_le_iff₀ hw).mp hR
  obtain ⟨t, ht⟩ := depth_exists (by norm_num : (0 : ℝ) < 32)
    (show 8 * 32 ≤ w * R by linarith)
  have h : Resolution R w t := ⟨hw, hw₁, hf, ht⟩
  have hR₀ := h.positive
  have h₁ : (1 : ℝ) ≤ 1 + n + 512 / w := by
    have h₀ : 0 < 512 / w := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro x hx
    exact (c.bounded h hp hwr hx).trans (le_mul_of_one_le_left hb.le h₁)
  intro x hx y hy
  by_cases hxy : dist x y ≤ w / 256
  · refine (c.change_near h hp hwr hx hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (n : ℝ) ≤ 1 + n + 512 / w by linarith [show 0 < 512 / w by positivity])
      hb.le) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add (c.bounded h hp hwr hx)
    (c.bounded h hp hwr hy)).trans ?_)
  exact cost_far n hb.le hw ((le_of_not_ge hxy).trans (le_add_of_nonneg_right (by positivity)))

end UniqueCFT.Lattice.Collision
end
