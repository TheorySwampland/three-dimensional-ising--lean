module

public import UniqueCFT.Lattice.Curve.CrossingSeparator
public import UniqueCFT.Lattice.Curve.SeparatorBridge

/-! The local measurement is paid by a finite contact decomposition.
All comparison disks may be chosen at the same admissible radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Planar Set Metric Filter
open scoped Topology

variable {U W V : Set ℂ} {q e : ℂ} {l κ b K ρ : ℝ} {allowed : ℝ → Prop}

theorem RelativeData.comparison (h : RelativeData U W V q e l κ b K ρ)
    (g : CrossingScale l κ b K ρ) (ha : ∃ᶠ r in 𝓝[>] (0:ℝ), allowed r) :
    PlanePartition.AxialComparison allowed U W V q e l κ ρ := by
  obtain ⟨S⟩ := h.separator g
  obtain ⟨hw,hd⟩ := h.windows g
  obtain ⟨hfirst,_⟩ := disjoint_union_right.mp hd
  obtain ⟨hbase,hleft⟩ := disjoint_union_right.mp hfirst
  obtain ⟨w,ht⟩ := S.bridge hw.base hw.base_bound hw.right_bound
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hw.gap,hw.base_left.symm⟩,
      hleft.symm⟩) hw.base_right.symm hbase ha
  exact ⟨g.r,g.d,g.s,w,g.radius,g.within,g.width,g.thin,g.cone,g.height,g.pole,ht⟩

theorem CrossingData.comparison (h : CrossingData U W V q e l κ b K ρ)
    (g : CrossingScale l κ b K ρ) (ha : ∃ᶠ r in 𝓝[>] (0:ℝ), allowed r) :
    PlanePartition.AxialComparison allowed U W V q e l κ ρ :=
  h.relative.comparison g ha

end UniqueCFT.Entropy.Sweep.Curve
end
