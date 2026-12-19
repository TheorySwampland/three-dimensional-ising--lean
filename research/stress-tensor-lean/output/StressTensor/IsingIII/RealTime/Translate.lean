module

public import StressTensor.IsingIII.RealTime.Gap

/-! The endpoint times and the stress center translate together.
This identifies a general Euclidean segment with a time-zero insertion,
including the normalization of the two gaps. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot join_shift)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Coupling Wick.Locality

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {f g : Radial.Ambient (Probe.law μ p)} {l r s : ℝ}

theorem segment_translate (hf : Joint.Capped (μ := Probe.law μ p) f)
    (hg : Joint.Capped (μ := Probe.law μ p) g)
    (he : shiftLp hμ (timeShiftVec 2 s) f = g) (l r : ℝ) :
    segment M hμ hf l r = segment M hμ hg (s+l) (s+r) := by
  have hh (x : Bulk (Probe.law μ p)) :
      Wick.sampleShift hμ s (multiplier hf x) =
        multiplier hg (Wick.sampleShift hμ s x) := by
    apply Lp.ext
    have hs := Radial.shift_ae hμ (timeShiftVec 2 s) f
    rw [he] at hs
    refine ((sample_ae hμ s _).trans
      ((tick_preserving hμ s).quasiMeasurePreserving.ae_eq_comp (multiplier_ae hf x))).trans ?_
    refine EventuallyEq.trans ?_ (multiplier_ae hg _).symm
    filter_upwards [hs, sample_ae hμ s x] with ω h₁ h₂
    rw [h₁, h₂]
    rfl
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [segment_inner, segment_inner, ← (Wick.sampleShift hμ s).inner_map_map, hh,
    shift_receive, shift_receive]

theorem place_time (q : Point 2) :
    timeShiftVec 2 (q 0) + join 0 (foot q) = q := by
  have he := join_shift (q 0) (join 0 (foot q))
  rw [join_zero, sub_zero, foot_join, join_foot, Wick.physical_time_vec] at he
  exact (add_comm _ _).trans he

variable {z : ℝ → NormalizationFactor} {Δ : ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {ha : IsVanishingMesh a} {ρ : ℝ}

/-- A single translated stress segment with its actual endpoints. -/
theorem Source.bare_at (D : Source h p ha) (M : Unit.Model μ R p) (q : Point 2) (A : Tensor)
    (hl : l < q 0) (hr : q 0 < r) (hρ : 0 < ρ) (hle : ρ ≤ min (q 0 - l) (r - q 0)) :
    D.bare M (foot q) A (sub_pos.mpr hl) (sub_pos.mpr hr) =
      segment M (tangent h p ha) (D.capped q A hρ) l r := by
  rw [D.bare_eq M _ _ _ _ hρ hle]
  have he := D.translate (timeShiftVec 2 (q 0)) (join 0 (foot q)) ρ A
  rw [place_time] at he
  rw [segment_translate M _ _ (D.capped q A hρ) he, show q 0 + -(q 0 - l) = l by ring,
    show q 0 + (r - q 0) = r by ring]

end StressTensor.IsingIII.RealTime
end
