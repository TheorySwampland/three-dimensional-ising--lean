module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Retain
public import UniqueCFT.Lattice.Loop.Splice.Inward.Ends
public import UniqueCFT.Lattice.Curve.Flex
import Mathlib.Tactic.Linarith

/-! The transverse cut remains valid during all changes of the two
thresholds. Its two terminal groups are independent of the changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track)

theorem valid : p.plan.Valid := by
  have hw := placed p.rad p.b p.s p.d p.L
  refine ⟨fun _ hz => p.bounded hz,fun _ hz => p.inlet hz,fun _ hz => p.outlet hz,
    hw.base_left.symm,hw.base_right.symm,p.hole_inside,p.hole_deep,p.middle,
    fun _ hz => (p.narrow_joint hz).le,fun _ hz => p.on_axis hz,?_,?_,p.ends,p.groups⟩
  · intro i z hz
    exact p.retained hz.1 ((show p.plan.coord i z ≤ 3*p.ρ/2 from hz.2).trans
      (by linarith only [p.size]))
  intro i z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact p.buffer hw.1.1 hw.2 ((show p.plan.coord i w ≤ 3*p.ρ/2 from hw.1.2).trans
    (by linarith only [p.size])) hd

theorem flex_valid {a b : ℝ} (H : p.plan.Bend a b) : (p.plan.flex H).Valid := by
  apply p.valid.flex
  · intro i
    rw [LineCut.flex_keep]
    exact fun _ hz => p.retained hz.1 (hz.2.trans H.high)
  intro i
  rw [LineCut.flex_cut]
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact p.buffer hw.1 (H.low.trans hw.2.1) (hw.2.2.trans H.high) hd

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
