module

public import StressTensor.IsingIII.WardCharge.Observable.Annulus.Cutoff
public import UniqueCFT.Conformal.Radial.Ball
import StressTensor.Shear.Cube
import Mathlib.Tactic.Linarith

/-! The shell prediction uses the coordinate sup norm, while the two
observation regions and the cutoff are defined using Euclidean radius.
The margins below keep the whole prediction ball in the open annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- A prediction ball twice the shell radius stays in the annulus. -/
theorem ball_in_annulus {r : ℝ} (hr : 0 < r) {x : Point 2}
    (hx : 9 * r / 4 ≤ radius x ∧ radius x ≤ 11 * r / 4) :
    Metric.ball x (2 * (r / 100)) ⊆ {u | 2 * r < radius u ∧ radius u < 3 * r} := by
  intro u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have hd := Shear.radius_bound (u - x)
  constructor
  · have h := radius_triangle x u 0
    rw [sub_zero, sub_zero, radius_sub x u] at h
    linarith only [hx.1, hr, hu, hd, h]
  · have h := radius_triangle u x 0
    rw [sub_zero, sub_zero] at h
    linarith only [hx.2, hr, hu, hd, h]

/-- The same margin gives strict separation from all exterior tests,
including tests meeting either of the two boundary spheres. -/
theorem annulus_separation {r : ℝ} (hr : 0 < r) {x : Point 2}
    (hx : 9 * r / 4 ≤ radius x ∧ radius x ≤ 11 * r / 4) {u : Point 2}
    (hu : radius u ≤ 2 * r ∨ 3 * r ≤ radius u) : r / 100 < ‖u - x‖ := by
  by_contra! he
  have h : u ∈ Metric.ball x (2 * (r / 100)) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  obtain ⟨hl, hh⟩ := ball_in_annulus hr hx h
  exact hu.elim hl.not_ge hh.not_ge

/-- Translating an inner test by less than r/2 keeps its entire closed
support strictly inside the inner radius of the annulus. -/
theorem shifted_inside {r : ℝ} (hr : 0 < r) {x : Point 2} (hx : radius x < r / 2)
    {f : RealTest} (hf : tsupport ⇑f ⊆ inside r) :
    ∀ u ∈ tsupport ⇑(f.compSubConstCLM ℝ x), radius u < 2 * r := by
  intro u hu
  change u ∈ tsupport (⇑f ∘ ⇑(Homeomorph.subRight x)) at hu
  rw [tsupport_comp_eq_preimage] at hu
  have h : u ∈ insideAt x r := hf hu
  exact lt_trans (show radius u < r + radius x from insideAt_contained x r h)
    (by linarith only [hr, hx])

end StressTensor.IsingIII.WardCharge.Observable
end
