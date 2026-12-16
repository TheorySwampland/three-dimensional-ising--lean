module

public import UniqueCFT.Lattice.Curve.CrossingData
public import UniqueCFT.Lattice.Narrow.RelativeCone

/-! The transversal disk comparisons only meet the free part of a
quantum boundary. The intervening cone may therefore include already
measured points belonging to the common classical region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Planar Narrow Set Metric Geometry.Kelvin

structure RelativeData (U W V : Set ℂ) (q e : ℂ) (l κ b K ρ : ℝ) : Prop where
  partition : PlanePartition U W V
  into : RelativeCone U W q l κ e
  away : RelativeCone V W q l κ (-e)
  origin : q ∈ closure U
  near : (closure V ∩ ball q ρ).Nonempty
  regular : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l → ρ ≤ dist p q →
    p ∉ closure W ∧ ∃ n : ℂ, QuadraticAt U p n K ∧ b ≤ dot n (-e)

theorem CrossingData.relative {U W V : Set ℂ} {q e : ℂ} {l κ b K ρ : ℝ}
    (h : CrossingData U W V q e l κ b K ρ) : RelativeData U W V q e l κ b K ρ :=
  ⟨h.partition,h.into.relative W,h.away.relative W,h.origin,h.near,h.regular⟩

end UniqueCFT.Entropy.Sweep.Curve
end
