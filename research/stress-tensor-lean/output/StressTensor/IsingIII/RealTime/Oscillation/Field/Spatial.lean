module

public import StressTensor.IsingIII.RealTime.Oscillation.Field.Shift
public import UniqueCFT.Conformal.Magnetic.HeatTranslation

/-! Tangential shifts commute with the signed time displacement of the
sample. On the original magnetic Hilbert space they implement the same
translation before and after inserting a bounded shell representative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ)
open scoped InnerProductSpace SchwartzMap

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Oscillation

theorem join_add (v y : Place) : join 0 v + join 0 y = join 0 (y+v) := by
  funext i
  cases i using Fin.cases <;> simp [add_comm]

variable {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)

theorem slide_ae (v : Place) (x : Bulk η) :
    Wick.slide hη v x =ᵐ[η.toMeasure] x ∘ Coupling.shift (join 0 v) :=
  Lp.coeFn_compMeasurePreserving x (shift_preserving hη (join 0 v))

theorem slide_shift (v : Place) (t : ℝ) (x : Bulk η) :
    Wick.sampleShift hη t (Wick.slide hη v x) = Wick.slide hη v (Wick.sampleShift hη t x) := by
  apply Lp.ext
  refine ((Wick.Locality.sample_ae hη t _).trans
    ((Wick.Locality.tick_preserving hη t).quasiMeasurePreserving.ae_eq_comp
      (slide_ae hη v x))).trans ?_
  refine EventuallyEq.trans ?_ ((slide_ae hη v _).trans
    ((shift_preserving hη (join 0 v)).quasiMeasurePreserving.ae_eq_comp
      (Wick.Locality.sample_ae hη t x))).symm
  refine Eventually.of_forall fun ω => ?_
  simp only [Function.comp_apply, Wick.Locality.tick, Wick.Locality.compose_shift,
    add_comm (join 0 v)]

theorem slide_multiplier (v : Place) {f g : Radial.Ambient η}
    (hf : Joint.Capped (μ := η) f) (hg : Joint.Capped (μ := η) g)
    (he : shiftLp hη (join 0 v) f = g) (x : Bulk η) :
    Wick.slide hη v (multiplier hf x) = multiplier hg (Wick.slide hη v x) := by
  apply Lp.ext
  have hs := Radial.shift_ae hη (join 0 v) f
  rw [he] at hs
  refine ((slide_ae hη v _).trans
    ((shift_preserving hη (join 0 v)).quasiMeasurePreserving.ae_eq_comp
      (multiplier_ae hf x))).trans ?_
  refine EventuallyEq.trans ?_ (multiplier_ae hg _).symm
  filter_upwards [hs, slide_ae hη v x] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

variable (M : Unit.Model μ R p) (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem receive_slide (v : Place) (t : ℝ) (x : GNS.space R) :
    M.receiveIso hμ t (GNS.translation R (join 0 v) x) = Wick.slide hμ v (M.receiveIso hμ t x) := by
  rw [M.receiveIso_apply, M.receiveIso_apply, M.identification_apply, M.translation,
    M.identification_apply, Wick.identification_spatial]
  exact slide_shift hμ v t _

theorem segment_space (v : Place) {f g : Radial.Ambient (Probe.law μ p)}
    (hf : Joint.Capped (μ := Probe.law μ p) f) (hg : Joint.Capped (μ := Probe.law μ p) g)
    (he : shiftLp hμ (join 0 v) f = g) (l r : ℝ) (z : GNS.space R) :
    GNS.translation R (join 0 v) (segment M hμ hf l r z) =
      segment M hμ hg l r (GNS.translation R (join 0 v) z) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨x, rfl⟩ : ∃ w, GNS.translation R (join 0 v) w = x :=
    ⟨GNS.translation R (-(join 0 v)) x, by
      rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add, add_neg_cancel,
        GNS.translation_zero, one_apply_eq_self]⟩
  rw [GNS.inner_translation, segment_inner, segment_inner, receive_slide, receive_slide,
    ← slide_multiplier hμ v hf hg he, LinearIsometry.inner_map_map]

theorem undo_space (R : WightmanFamily 2) (v : Point 2) (m : ℕ) (s : ℝ) (x : GNS.space R) :
    GNS.translation R v (undo R m s x) = undo R m s (GNS.translation R v x) := by
  have hp := PointMatrix.translation_preserves R v
  rw [undo, Band.lift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Band.commute_packet hp, Band.proj_commute hp]

theorem undo_adjoint_space (R : WightmanFamily 2) (v : Point 2) (m : ℕ)
    (s : ℝ) (x : GNS.space R) :
    GNS.translation R v ((undo R m s).adjoint x) = (undo R m s).adjoint (GNS.translation R v x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← ContinuousLinearMap.adjoint_inner_left, GNS.adjoint_translation,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← undo_space, ← GNS.adjoint_translation, ContinuousLinearMap.adjoint_inner_left]

end Oscillation
end StressTensor.IsingIII.RealTime
end
