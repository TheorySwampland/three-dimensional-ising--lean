module

public import StressTensor.IsingIII.RealTime.Form
public import StressTensor.IsingIII.RealTime.Translate
public import StressTensor.IsingIII.RealTime.Unit.Generation
public import UniqueCFT.Conformal.Modular.Locality.Displacement

/-! Cutting a shifted plane multiplication off from the rest of an
experiment at either sign of the Euclidean time. The remaining sample
vector can be any square-integrable reading on the opposite side. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {m : TemperedField → ℝ} (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    {s t : ℝ} {X : Bulk (Probe.law μ p)}

theorem plane_zero (x : GNS.space R) :
    M.identification hμ (M.planeOp hμ 0 hm.op x) = hm.op (M.identification hμ x) := by
  rw [Unit.Model.planeOp, neg_zero, (Edge.clock R).zero, one_mul, mul_one]
  exact (M.identification hμ).apply_symm_apply _

theorem plane_symmetric (x y : GNS.space R) :
    ⟪M.planeOp hμ 0 hm.op x,y⟫_ℂ = ⟪x,M.planeOp hμ 0 hm.op y⟫_ℂ := by
  rw [← (M.identification hμ).inner_map_map,
    ← (M.identification hμ).inner_map_map x, plane_zero, plane_zero,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hm.selfAdjoint.star_eq]

theorem reverse_above (hx : X ∈ record (Probe.law μ p) (above (-s))) :
    reverse hμ X ∈ record (Probe.law μ p) (below s) := by
  have hg := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hl := Wick.timeMirror.sample_local (above (-s))
  rw [show Wick.timeMirror.motion ⁻¹' above (-s) = below s by
    ext q
    simp [above, below, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection]] at hl
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hg.mk X ∘ Wick.timeMirror.sample, hg.stronglyMeasurable_mk.comp_measurable hl,
      (reverse_ae hμ X).trans ((Wick.timeMirror.preserving hμ).quasiMeasurePreserving.ae_eq_comp
        hg.ae_eq_mk)⟩

theorem product_compress (ht : 0 ≤ t) (x : GNS.space R) :
    (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (product hμ M.reconstruction hm (M.J x) ht).val =
      M.identification hμ (M.planeOp hμ 0 hm.op ((timeHeat R).T t x)) := by
  rw [plane_zero, M.identification_apply, M.heat ht]
  exact project_product hμ M.reconstruction hm (M.J x) ht

theorem forward (ht : 0 ≤ t) (x : GNS.space R)
    (hx : X ∈ record (Probe.law μ p) (below s)) :
    ⟪X,Wick.sampleShift hμ s (product hμ M.reconstruction hm (M.J x) ht).val⟫_ℂ =
      ⟪X,M.receiveIso hμ s (M.planeOp hμ 0 hm.op ((timeHeat R).T t x))⟫_ℂ := by
  have hy := shift_above hμ (t := 0)
    (product hμ M.reconstruction hm (M.J x) ht).property s
  rw [zero_add] at hy
  rw [separate_at hμ hx hy, separate_at hμ hx (receive_above M hμ s _),
    shift_add, neg_add_cancel, shift_zero, product_compress,
    compress_right M hμ le_rfl, sub_self, (timeHeat R).zero]

theorem backward (ht : 0 ≤ t) (x : GNS.space R)
    (hx : X ∈ record (Probe.law μ p) (above (-s))) :
    ⟪X,reverse hμ (Wick.sampleShift hμ s (product hμ M.reconstruction hm (M.J x) ht).val)⟫_ℂ =
      ⟪X,M.receiveIso hμ (-s) (M.planeOp hμ 0 hm.op ((timeHeat R).T t x))⟫_ℂ := by
  rw [← (reverse hμ).inner_map_map, reverse_twice, forward M hμ hm ht x (reverse_above hμ hx),
    ← (reverse hμ).inner_map_map X (M.receiveIso hμ (-s) _), reverse_receive, neg_neg]

end StressTensor.IsingIII.RealTime.Transverse
end
