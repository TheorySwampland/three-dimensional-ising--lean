module

public import StressTensor.IsingIII.EvenPair.Truncate.Window
public import StressTensor.IsingIII.EvenPair.Truncate.Scalar
public import StressTensor.IsingIII.EvenPair.Net.Basic

/-! Bounded plane multipliers on translated magnetic windows use the
original vacuum identification. Their product is read on the same
Euclidean configuration as the unbounded magnetic product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open Filter MeasureTheory Metric UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le
open UniqueCFT.Coupling UniqueCFT.Entropy.Planar

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

include hK in
theorem measurable_window (X : Plane.Place) (n : ℕ) :
    AEStronglyMeasurable[globalGerm] (F.limit hμ (Point.window X n))
      (Probe.law μ p).toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mp
    ((F.regular_radial hμ hK).onTrials (Point.window X n)).property

def operator (X : Plane.Place) (n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  (M.identification hμ).symm.conjStarAlgEquiv
    (Plane.cutoff_record (measurable_window hμ F hK X n)
      (Plane.logHeight_nonneg K (HeatField.scale n))).op

theorem operator_apply (X : Plane.Place) (n : ℕ) (v : GNS.space R) :
    M.identification hμ (operator M hμ F hK X n v) =
      (Plane.cutoff_record (measurable_window hμ F hK X n)
        (Plane.logHeight_nonneg K (HeatField.scale n))).op (M.identification hμ v) := by
  rw [operator, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

theorem operator_ae (X : Plane.Place) (n : ℕ) (v : GNS.space R) :
    (M.identification hμ (operator M hμ F hK X n v)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => (Modular.truncate (Plane.logHeight K (HeatField.scale n))
        (F.limit hμ (Point.window X n) ω) : ℂ) * (M.identification hμ v).val ω := by
  rw [operator_apply]
  exact (Plane.cutoff_record (measurable_window hμ F hK X n)
    (Plane.logHeight_nonneg K (HeatField.scale n))).op_ae _

theorem operator_norm (X : Plane.Place) (n : ℕ) :
    ‖operator M hμ F hK X n‖ ≤ Plane.logHeight K (HeatField.scale n) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Plane.logHeight_nonneg _ _)
  intro x
  rw [← (M.identification hμ).norm_map, operator_apply, ← (M.identification hμ).norm_map x]
  exact (Plane.cutoff_record (measurable_window hμ F hK X n)
    (Plane.logHeight_nonneg K (HeatField.scale n))).op.le_of_opNorm_le
      (Plane.cutoff_op_bound (measurable_window hμ F hK X n)
        (Plane.logHeight_nonneg K (HeatField.scale n))) _

theorem operator_mem (D : Records (Probe.law μ p)) (X : Plane.Place) (n : ℕ) :
    operator M hμ F hK X n ∈ planeNet M hμ D (ball (Plane.planar X) (3 * HeatField.scale n)) := by
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp
    ((F.regular_radial hμ hK).limit_local (Point.window X n))
  exact D.represent_reading_mem (M.identification hμ).symm isOpen_ball
    (nonempty_ball.mpr (mul_pos (by norm_num) (HeatField.scale_mem n).1)) (window_region X n)
    (Plane.compact_region _)
    (Plane.cutoff_record (measurable_window hμ F hK X n)
      (Plane.logHeight_nonneg K (HeatField.scale n)))
    (Plane.cutoff_record hm (Plane.logHeight_nonneg K (HeatField.scale n))).measurable

#check @measurable_window
#print axioms measurable_window
#check @operator
#print axioms operator
#check @operator_apply
#print axioms operator_apply
#check @operator_ae
#print axioms operator_ae
#check @operator_norm
#print axioms operator_norm
#check @operator_mem
#print axioms operator_mem

end StressTensor.IsingIII.EvenPair.Truncate
end
