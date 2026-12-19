module

public import StressTensor.IsingIII.RealTime.Transverse.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same Euclidean four-point experiment in the two orderings.
The two exterior gaps are independent. Its two plane vectors may be
arbitrary square-integrable readings. -/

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

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (ξ η : GNS.space R)
    {m : TemperedField → ℝ} (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    {H K s ρ : ℝ}

/-- The first endpoint is in positive time and the reading and second
endpoint move together in the direction of decreasing Euclidean time. -/
def experiment (A : Tensor) (m : TemperedField → ℝ) (ρ H K s : ℝ) : ℂ :=
  ∫ ω, conj ((M.identification (tangent h p ha) ξ).val (tick H ω)) *
    (D.data.stress (join 0 y) ρ A ω : ℂ) * ((m (tick (-s) ω) : ℂ) *
      (M.identification (tangent h p ha) η).val (tick (-(K+s)) ω)) ∂(Probe.law μ p).toMeasure

theorem experiment_positive (A : Tensor) (hH : 0 < H) (hK : 0 ≤ K) (hs : 0 < s)
    (hρ : 0 < ρ) (hle : ρ ≤ min s H) :
    experiment D M y ξ η A m ρ H K s =
      conj ⟪M.planeOp (tangent h p ha) 0 hm.op ((timeHeat R).T K η),
        D.bare M y A hs hH ξ⟫_ℂ := by
  have hx : multiplier (D.capped (join 0 y) A hρ) (M.receiveIso (tangent h p ha) H ξ)
      ∈ record (Probe.law μ p) (above (-s)) := by
    refine multiplier_local _ (Radial.localSpace_mono _ ?_ (D.localized _ A hρ))
      (receive_right M _ (by linarith : -s ≤ H) ξ)
    intro q hq
    exact lt_of_le_of_lt (neg_le_neg (le_min_iff.mp hle).1) (inside_time y ρ hq).1
  rw [D.bare_eq M y A hs hH hρ hle, segment_inner, inner_conj_symm,
    ← backward M _ hm hK η hx, multiplier_symmetric, multiplier_inner]
  apply integral_congr_ae
  have hp := mirror_product_ae (tangent h p ha) M.reconstruction hm (M.J η) s hK
  have ha' := (reverse_ae (tangent h p ha) _).trans hp
  filter_upwards [ha', sample_ae (tangent h p ha) H (M.identification (tangent h p ha) ξ).val]
    with ω h₁ h₂
  rw [h₁, M.receiveIso_apply, h₂]
  rfl

theorem experiment_negative (A : Tensor) (hs : 0 < s) (hl : 0 ≤ H-s) (hr : 0 < K-s)
    (hρ : 0 < ρ) (hle : ρ ≤ min (K-s) s) :
    experiment D M y ξ η A m ρ H K (-s) =
      conj ⟪η,D.bare M y A hr hs
        (M.planeOp (tangent h p ha) 0 hm.op ((timeHeat R).T (H-s) ξ))⟫_ℂ := by
  have hx : multiplier (D.capped (join 0 y) A hρ)
      (M.receiveIso (tangent h p ha) (-(K-s)) η) ∈ record (Probe.law μ p) (below s) := by
    refine multiplier_local _ (Radial.localSpace_mono _ ?_ (D.localized _ A hρ))
      (receive_left M _ (by linarith : -(K-s) ≤ s) η)
    intro q hq
    exact lt_of_lt_of_le (inside_time y ρ hq).2 (le_min_iff.mp hle).2
  rw [D.bare_eq M y A hr hs hρ hle, segment_inner, ← multiplier_symmetric,
    ← forward M _ hm hl ξ hx, inner_conj_symm, multiplier_inner]
  apply integral_congr_ae
  filter_upwards [shift_product_ae (tangent h p ha) M.reconstruction hm (M.J ξ) s hl,
    sample_ae (tangent h p ha) (-(K-s)) (M.identification (tangent h p ha) η).val]
      with ω h₁ h₂
  rw [h₁, M.receiveIso_apply, h₂, sub_add_cancel, neg_neg, ← sub_eq_add_neg,
    map_mul, Complex.conj_ofReal, M.identification_apply]
  ring

theorem phase_positive (i j : Fin 3) (hH : 0 < H) (hK : 0 ≤ K) (hs : 0 < s)
    (hρ : 0 < ρ) (hle : ρ ≤ min s H) :
    conj (phase i j) * experiment D M y ξ η (component i j) m ρ H K s =
      ⟪ξ,D.gap M y i j hH hs
        (M.planeOp (tangent h p ha) 0 hm.op ((timeHeat R).T K η))⟫_ℂ := by
  rw [experiment_positive D M y ξ η hm _ hH hK hs hρ hle, D.gap_hermitian,
    D.gap_inner, map_mul]

theorem phase_negative (i j : Fin 3) (hs : 0 < s) (hl : 0 ≤ H-s) (hr : 0 < K-s)
    (hρ : 0 < ρ) (hle : ρ ≤ min (K-s) s) :
    conj (phase i j) * experiment D M y ξ η (component i j) m ρ H K (-s) =
      ⟪(timeHeat R).T (H-s) ξ,M.planeOp (tangent h p ha) 0 hm.op
        (D.gap M y i j hs hr η)⟫_ℂ := by
  rw [experiment_negative D M y ξ η hm _ hs hl hr hρ hle, ← plane_symmetric,
    D.gap_hermitian, D.gap_inner, map_mul]

end StressTensor.IsingIII.RealTime.Transverse
end
