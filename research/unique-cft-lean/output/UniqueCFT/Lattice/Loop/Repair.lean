module

public import UniqueCFT.Entropy.Repair.Sample
public import UniqueCFT.Lattice.Loop.Measured

/-! The four-arc repair on precisely the same critical state, length
scale and original radii as the original moving cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D Filter Real UniqueCFT.Geometry UniqueCFT.Geometry.FourArc Entropy
open scoped Topology

variable (ν : CriticalState) {N R r a β : ℝ}

/-- The ten angular pressure profiles and four interior remainders
of the finite-mesh experiment. -/
def planeRepair (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) (β : ℝ) : RepairSample :=
  Repair.sample (planeStripEntropy ν).site hn hR hr ha β

theorem planeRepair_balanced (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ha : Tiny a)
    (hb : 0 ≤ β) (hw : β ≤ 2 * a) : (planeRepair ν hn hR hr ha β).Balanced a :=
  Repair.balanced (planeStripEntropy ν).submod (planeStripEntropy ν).translate
    (planeStripEntropy ν).site hn hR hr ha hb hw

theorem planeRepair_bulk (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2 * R)
    (ha : Tiny a) (hb : 0 ≤ β) (hp : β ≤ π) (I J H : ℝ) :
    ((planeLoop ν hn hr hg).read (planeLoop_admissible ν hn hr hg hb hp) I J H).read.bulk =
    (planeRepair ν hn hR hr ha β).bulk :=
  Repair.loop_bulk (planeStripEntropy ν) hn hR hr ha β (Sweep.ArcLoop.Gap.scaled hn hr hg)

/-- Uniformity in the scale, radii and cutoff survives the conversion
from the exact balance to the bound used in the two-aperture test. -/
theorem planeRepair_torque :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (N R r β : ℝ) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
      (ha : Tiny a), 0 ≤ β → β ≤ 2 * a →
      let p := planeRepair ν hn hR hr ha β
      |p.reduced.torque a p.bulk| ≤ 96 * a * p.cost := by
  filter_upwards [RepairSample.eventually_torque_bound] with a he N R r β hn hR hr ha hb hw
  exact he _ (planeRepair_balanced ν hn hR hr ha hb hw)

end UniqueCFT
end
