module

public import UniqueCFT.Lattice.Curve.CrossingScale

/-! Local interface hypotheses for an axial measurement. Quadratic
control is imposed only on the free interface outside the probe disk.
In particular no smoothness is required at the center itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Planar Narrow Set Metric Geometry.Kelvin

structure CrossingData (U W V : Set ℂ) (q e : ℂ) (l κ b K ρ : ℝ) : Prop where
  partition : PlanePartition U W V
  into : InwardCone U q l κ e
  away : InwardCone V q l κ (-e)
  origin : q ∈ closure U
  near : (closure V ∩ ball q ρ).Nonempty
  regular : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l → ρ ≤ dist p q →
    p ∉ closure W ∧ ∃ n : ℂ, QuadraticAt U p n K ∧ b ≤ dot n (-e)

end UniqueCFT.Entropy.Sweep.Curve
end
