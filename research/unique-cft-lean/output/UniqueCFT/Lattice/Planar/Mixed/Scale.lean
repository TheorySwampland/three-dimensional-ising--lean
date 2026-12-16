module

public import UniqueCFT.Lattice.Planar.Mixed.ScaleSample
public import UniqueCFT.Lattice.Planar.Mixed.Action

/-! Scale symmetry of the law acts on the physical record net and
the plane diagonal by the same vacuum preserving unitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Geometry.Wedge MeasureTheory Coupling Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {Δ r : ℝ} (hs : IsScaleCovariant μ Δ)

include hμ hs

theorem mixedAction_scale (hr : 0 < r) : D.MixedAction (fun z => r • z) := by
  let hc := inv_pos.mpr (Real.rpow_pos_of_pos hr (Δ-3))
  let L := ScaleSample.plane hr
  exact D.mixedAction_of_germ (f := L.toHomeomorph) (φ := ScaleSample.sample hr hc)
    hμ L.symm.lipschitzWith L.lipschitzWith (ScaleSample.preserving hs hr)
    (ScaleSample.germ_pair hr hc)

theorem mixedAction_shrink (c : ℂ) (hr : 0 < r) :
    D.MixedAction (fun z => r • z - (r-1) • c) := by
  have hm : D.MixedAction (fun z => z - (r-1) • c) := by
    simpa only [rotation_apply,Circle.coe_one,one_mul] using
      D.mixedAction_rigid hμ 1 ((r-1) • c)
  exact hm.comp (D.mixedAction_scale hμ hs hr)

end UniqueCFT.Entropy.Planar.Records
end
