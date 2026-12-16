module

public import UniqueCFT.Model.Report.Null.ReadContinuous
public import UniqueCFT.Conformal.Radial.ScalarLevel
public import UniqueCFT.Lattice.Report.Arc.Descent

/-! The real central reading of a report direction. The ordered
density furnishes a continuous choice of representative. The
translation-invariant projection removes the coboundary ambiguity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Radial (scalarLevel symmetricLevel symmetricProjection)
open _root_.UniqueCFT.Report.Radial (Space Weight)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {Y : Type} [Fintype Y] {K : Kernel Y} (hL : Local K R) (hr : R < 1/2)
    (w : Weight) (a : Y)

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

def centralReading : ↥(localized Y) →ₗ[ℝ] ↥(scalarLevel hμ hcf) :=
  (symmetricProjection hμ hcf 3).toLinearMap.comp (radialRead hμ hcf hL hr a 3)

def center : Space Y →L[ℝ] ↥(scalarLevel hμ hcf) where
  toLinearMap := (centralReading hμ hcf hL hr a).comp (Arc.root w a)
  cont := by
    let _ := localTopology Y
    exact (symmetricProjection hμ hcf 3).continuous.comp
      ((radialRead_continuous hμ hcf hL hr a 3).comp (Arc.root_continuous w a))

theorem center_apply (v : Space Y) :
    center hμ hcf hL hr w a v =
      symmetricProjection hμ hcf 3 (radialRead hμ hcf hL hr a 3 (Arc.root w a v)) := rfl

theorem center_descend (h₁ : centralReading hμ hcf hL hr a (Arc.one Y) = 0)
    (ht : ∀ (i : Site) f, centralReading hμ hcf hL hr a (shiftMap Y i f) =
      centralReading hμ hcf hL hr a f) (f : ↥(localized Y)) {r C : ℝ}
    (hf : Decay r C f.val) (hw : w.value^2*r < 1) :
    center hμ hcf hL hr w a (bracket w a f.val) = centralReading hμ hcf hL hr a f := by
  obtain ⟨Z,hZ⟩ := Arc.root_gap a f hf hw
  have he := congrArg (centralReading hμ hcf hL hr a) hZ
  rw [map_sub,map_sub,map_smul,h₁,smul_zero,sub_zero,map_sum] at he
  simp only [map_sub,ht,sub_self,Finset.sum_const_zero] at he
  exact (sub_eq_zero.mp he).symm

end UniqueCFT.Report.Projection
end
