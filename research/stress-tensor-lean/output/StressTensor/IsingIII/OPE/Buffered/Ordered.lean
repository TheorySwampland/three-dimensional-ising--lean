module

public import StressTensor.IsingIII.OPE.Buffered.Main
public import StressTensor.IsingIII.OPE.Buffered.Exchange
public import StressTensor.IsingIII.RealTime.Chain.Magnetic
public import StressTensor.IsingIII.RealTime.Chain.Mixed
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A magnetic pair at distinct times is the product of the two
single-site operators, with any cut strictly between the sites.
First shrink both shells so even an arbitrarily small time gap fits. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

/-- Two magnetic points in time order, expressed in the same units
as the individual magnetic letters. -/
def orderedPair (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p) (q v : Point 2) {l m u : ℝ}
    (hl : l < q 0) (hq : q 0 < m) (hv : m < v 0) (hu : v 0 < u) :
    GNS.space R →L[ℂ] GNS.space R :=
  Chain.magnetic h ha M (foot q) (sub_pos.mpr hl) (sub_pos.mpr hq) *
    Chain.magnetic h ha M (foot v) (sub_pos.mpr hv) (sub_pos.mpr hu)

/-- Move both shells through the middle cut. Only the two *outer*
gaps have to accommodate the original radius ρ. -/
theorem orderedPair_inner (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p) (q v : Point 2) {l m u : ℝ}
    (hl : l < q 0) (hq : q 0 < m) (hv : m < v 0) (hu : v 0 < u)
    (hρ : 0 < ρ) (hL : ρ ≤ q 0 - l) (hU : ρ ≤ u - v 0)
    (hsep : ρ + ρ < dist q v) (ξ η : GNS.space R) :
    ⟪ξ, orderedPair h ha M q v hl hq hv hu η⟫_ℂ =
      ⟪M.receiveIso (tangent h p ha) l ξ, multiplier (Chain.magnetic_cap h p q hρ)
        (multiplier (Chain.magnetic_cap h p v hρ) (M.receiveIso (tangent h p ha) u η))⟫_ℂ := by
  obtain ⟨b,hb,hb'⟩ := exists_between
    (lt_min hρ (lt_min (sub_pos.mpr hq) (sub_pos.mpr hv)))
  obtain ⟨hbr,hbq,hbv⟩ := (show b < ρ ∧ b < m - q 0 ∧ b < v 0 - m by
    simpa only [lt_min_iff] using hb')
  have hf := Probe.representative_shell h p q
  have hg := Probe.representative_shell h p v
  rw [orderedPair, Chain.magnetic_at h ha M q hl hq hb (le_min (hbr.le.trans hL) hbq.le),
    Chain.magnetic_at h ha M v hv hu hb (le_min hbv.le (hbr.le.trans hU)),
    Chain.segment_mul M _ _ _ (hl.trans hq).le (hv.trans hu).le
      (Chain.shell_below hf hb hbq) (Chain.shell_above hg hb hbv),
    segment_inner, Chain.multiplier_packet]
  have hμ := tangent h p ha
  have hqv := hq.trans hv
  have h₁ : ρ ≤ |l - q 0| := by rw [abs_sub_comm]; exact hL.trans (le_abs_self _)
  have h₂ : ρ ≤ |l - v 0| := by
    rw [abs_sub_comm]
    exact le_trans (by linarith only [hL,hqv]) (le_abs_self _)
  have h₃ : ρ ≤ |u - q 0| := le_trans (by linarith only [hU,hqv]) (le_abs_self _)
  have h₄ : ρ ≤ |u - v 0| := hU.trans (le_abs_self _)
  exact (pair_exchange hf hg hb hbr.le hsep
    (plane_exterior hμ q h₁ (M.identification hμ ξ))
    (plane_exterior hμ v h₂ (M.identification hμ ξ))
    (plane_exterior hμ q h₃ (M.identification hμ η))
    (plane_exterior hμ v h₄ (M.identification hμ η))).symm

theorem dampedPair_neg (y : Place) (e : Point 2) (s t : ℝ) (hr : 0 < r) :
    dampedPair D M y (-e) s t r = dampedPair D M y e s t r := by
  have he : magneticPair D.data Δ (join 0 y) (-e) r = magneticPair D.data Δ (join 0 y) e r := by
    apply Lp.ext
    filter_upwards [magneticPair_ae D.coherent Δ (join 0 y) e hr,
      magneticPair_ae D.coherent Δ (join 0 y) (-e) hr] with ω h₁ h₂
    rw [h₁,h₂, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm
      (D.data.magnetic (join 0 y - (r/2) • e) (r/32) ω)]
  refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_
  rw [dampedPair_integral D M _ _ _ _ hr, dampedPair_integral D M _ _ _ _ hr, he]

end StressTensor.IsingIII.OPE.Buffered
end
