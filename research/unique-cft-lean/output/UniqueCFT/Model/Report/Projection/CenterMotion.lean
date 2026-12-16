module

public import UniqueCFT.Model.Report.Projection.CenterLayer
public import UniqueCFT.Conformal.Radial.Infinity
public import UniqueCFT.Lattice.Report.Null.Dense

/-! A primary state paired at infinity is insensitive to the center
of a finite translation. This proves invariance of the real projected
reading even before one chooses a stationary report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Lift Null Filter Coupling
open _root_.UniqueCFT.Radial (scalarLevel scalar_primary symmetricProjection_inner
  coordinate coordinate_inner reading_spec packetRadius packetRadius_pos
  outerPair outerPair_apply place_apply shiftLp_zero)
open scoped Classical Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {Y : Type} [Fintype Y] {K : Kernel Y} (hL : Local K R) (hr : R < 1/2)
    (a : Y) (i : Site) (f : ↥(localized Y))

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem outer_limit (u : scalarLevel hμ hcf) :
    Tendsto (fun r : ℝ => outerPair hμ hcf.1 3 u.val.val r (Null.read hμ hcf hL hr a f).val)
      atTop (𝓝 ⟪centralReading hμ hcf hL hr a f,u⟫) := by
  unfold centralReading
  rw [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,symmetricProjection_inner]
  have ht := reading_spec hcf.1 3 (Null.read hμ hcf hL hr a f)
  unfold _root_.UniqueCFT.Radial.HasCoordinate at ht
  refine (ht.inner (tendsto_const_nhds (x := u.val.val))).congr fun r => ?_
  rw [coordinate_inner _ _ _ _ (scalar_primary hμ hcf u).mode,outerPair_apply,
    place_apply,shiftLp_zero,real_inner_comm]

theorem center_finite_shift {j : ℕ} (hf : Reads (box j) f.val) :
    centralReading hμ hcf hL hr a (shiftMap Y i f) = centralReading hμ hcf hL hr a f := by
  apply ext_inner_right ℝ
  intro u
  refine tendsto_nhds_unique ((outer_limit hμ hcf hL hr a (shiftMap Y i f) u).congr' ?_)
    (outer_limit hμ hcf hL hr a f u)
  filter_upwards [eventually_ge_atTop (packetRadius j + radius (latticePoint 1 i))] with r hr'
  rw [read_shiftMap hμ hcf hL hr a i hf,read_finite hμ hcf hL hr a hf]
  exact _root_.UniqueCFT.Radial.Primary.outer_shift hμ hcf
    (scalar_primary hμ hcf u) (packetRadius_pos _) hr' (readField_box μ hL hr a j f.val)

theorem center_translation :
    centralReading hμ hcf hL hr a (shiftMap Y i f) = centralReading hμ hcf hL hr a f := by
  let _ := localTopology Y
  let L := centralReading hμ hcf hL hr a
  have hc : Continuous L := (_root_.UniqueCFT.Radial.symmetricProjection hμ hcf 3).continuous.comp
    (radialRead_continuous hμ hcf hL hr a 3)
  have ht := ((hc.comp (difference_continuous Y i)).tendsto f).comp (boxCut_limit a f)
  refine sub_eq_zero.mp ?_
  have hh : L ((shiftMap Y i - 1 : Module.End ℝ ↥(localized Y)) f) = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j => ?_)
    simp only [Function.comp_apply,LinearMap.sub_apply,one_apply_eq_self,map_sub]
    exact (sub_eq_zero.mpr (center_finite_shift hμ hcf hL hr a i _ (boxCut_reads a j f))).symm
  rw [LinearMap.sub_apply,one_apply_eq_self,map_sub] at hh
  exact hh

end UniqueCFT.Report.Projection
end
