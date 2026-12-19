module

public import StressTensor.IsingIII.DoubleCone.Region.Inverse
public import StressTensor.IsingIII.DoubleCone.Differential.Smooth
public import StressTensor.IsingIII.DoubleCone.Window.Transport

/-! The real-time chart and its two smooth changes of variable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open scoped Topology ContDiff

/-- The forward map is the physical chart from the unit double cone to
the right wedge. Both maps are used only away from their poles. -/
def chart : cone ≃ wedge where
  toFun z := ⟨g z, g_mem z.property⟩
  invFun z := ⟨gInv z, gInv_mem z.property⟩
  left_inv z := Subtype.ext (gInv_g z.property)
  right_inv z := Subtype.ext (g_gInv z.property)

theorem chart_apply (z : cone) : (chart z).val = g z := rfl
theorem chart_symm (z : wedge) : (chart.symm z).val = gInv z := rfl

theorem smooth_g : ContDiffOn ℝ ∞ g cone :=
  fun _ hz => (contDiffAt_g (d_pos hz)).contDiffWithinAt

theorem smooth_gInv : ContDiffOn ℝ ∞ gInv wedge :=
  fun _ hz => (contDiffAt_gInv (dInv_pos hz)).contDiffWithinAt

theorem smooth_scale : ContDiffOn ℝ ∞ scale cone :=
  fun _ hz => (contDiffAt_scale (d_pos hz)).contDiffWithinAt

theorem smooth_invScale : ContDiffOn ℝ ∞ invScale wedge :=
  fun _ hz => (contDiffAt_invScale (dInv_pos hz)).contDiffWithinAt

theorem forward : Window.Transport cone wedge g gInv :=
  ⟨isOpen_cone, isOpen_wedge, g_mapsTo, gInv_mapsTo, invOn.1, invOn.2,
    smooth_g.continuousOn, smooth_gInv⟩

theorem backward : Window.Transport wedge cone gInv g :=
  ⟨isOpen_wedge, isOpen_cone, gInv_mapsTo, g_mapsTo, invOn.2, invOn.1,
    smooth_gInv.continuousOn, smooth_g⟩

end StressTensor.IsingIII.DoubleCone
end
