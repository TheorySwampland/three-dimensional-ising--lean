module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryLimit
public import UniqueCFT.Conformal.Domain.PlaneGNS
public import UniqueCFT.Conformal.Spectrum.Actual

/-! Wick identification of the magnetic operator. For any actual
subsequential field law the thin-layer trace and the joint L² estimate
already determine the matrix elements of the original Wightman family.
Only localization is needed in addition to obtain the magnetic input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain (HeatField LocalAlgebra)
open Diamond.Domain.Magnetic.Plane (Reading Estimate Trace Boundary Localization)
open Diamond (MagneticInput)
open Diamond.Domain.Magnetic (smear realize integrated)
open scoped InnerProductSpace Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {F : Reading globalGerm μ.toMeasure}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (P : Estimate F (receiving hμ hR)) (Q : Trace F)

include P Q

theorem word_boundary {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (v : List RealTest) :
    Tendsto (fun t => smear (timeGroup R Diamond.time) (F.field (identification hμ hR) f)
      ((timeHeat R).T t (vector R v))) (𝓝[>] 0) (𝓝 (vector R (f :: v))) :=
  (actualPlane hμ (actualPair hR) (partner_spec hR)).word_tendsto hμ
    (actualPair hR) (partner_spec hR) P Q hf v

theorem boundary : Boundary (identification hμ hR) F (receiving hμ hR) := by
  intro f hf u v
  have ht : Tendsto HeatField.scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨HeatField.scale_tendsto, .of_forall fun n =>
      (HeatField.scale_mem n).1⟩
  have hv := (word_boundary hμ hR P Q hf v).comp ht
  rw [← inner_vector]
  refine ((tendsto_const_nhds (x := vector R u)).inner hv).congr fun n => ?_
  exact P.integrated_matrix (transfer hμ hR) hf (HeatField.scale_mem n) _ _

theorem magneticInput {N : ℝ → LocalAlgebra (GNS.vacuum R)}
    (hl : Localization (identification hμ hR) F N) :
    MagneticInput (timeHeat R) (realize R (integrated R (F.field (identification hμ hR)))) N :=
  P.magneticInput (transfer hμ hR) hl (boundary hμ hR P Q)

end UniqueCFT.GNS.Spectrum.Wick
end
