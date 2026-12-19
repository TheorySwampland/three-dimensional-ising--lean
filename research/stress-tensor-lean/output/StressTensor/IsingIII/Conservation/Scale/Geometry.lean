module

public import StressTensor.IsingIII.Conservation.Expectation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-! # From a sublinear lattice radius to a vanishing physical margin -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open Filter Asymptotics
open scoped Topology

/-- A lattice displacement in a radius-`r` cube moves the physical point
by at most `a r` in the sup norm. -/
theorem lattice_dist_le {a : ℝ} (ha : 0 < a) (p : Site) {z : Site} {r : ℕ}
    (hz : z ∈ box r) : dist (latticePoint a (p+z)) (latticePoint a p) ≤ a * r := by
  apply (dist_pi_le_iff (mul_nonneg ha.le (Nat.cast_nonneg r))).mpr
  intro i
  have hzi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  have he : |(z i : ℝ)| ≤ r := by
    rw [abs_le]
    exact_mod_cast hzi
  rw [Real.dist_eq, latticePoint, latticePoint, Pi.add_apply, Int.cast_add,
    mul_add, add_sub_cancel_left, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left he ha.le

/-- The small-radius condition written in little-o notation. -/
theorem sublinear_radius_iff (m : ℝ → ℕ) :
    (fun a => (m a : ℝ)) =o[𝓝[>] (0 : ℝ)] (fun a => 1 / a) ↔
      Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, 1 / a = 0 → (m a : ℝ) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact fun e => False.elim (div_ne_zero one_ne_zero (ne_of_gt ha) e)
  rw [isLittleO_iff_tendsto' h]
  simp only [one_div, div_inv_eq_mul, mul_comm]

theorem margin_tendsto {m : ℝ → ℕ}
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => a * (margin (m a) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : (fun a => a * (margin (m a) : ℝ)) =
      fun a => (8 : ℝ) * (a * (m a : ℝ) + a) := by
    funext a
    simp only [margin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [he]
  simpa only [zero_add, mul_zero] using (hm.add ha).const_mul (8 : ℝ)

theorem eventually_margin {m : ℝ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a * (margin (m a) : ℝ) ≤ δ :=
  (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    ((margin_tendsto hm).eventually (ge_mem_nhds hδ))

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
