module

public import StressTensor.IsingIII.RealTime.Transverse.Turn
import Mathlib.Tactic.Ring

/-! The two exchanged-time words are independent of the real displacement.
The spatial translation of the second word has a holomorphic continuation
through the full strip between the two separating planes. -/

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

def strip (d : ℝ) := {w : ℂ | |w.im| < d}

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (e : Circle) (y : Place)
    {ξ η : GNS.space R} {m : TemperedField → ℝ} {α β r ρ H K : ℝ}

theorem turn_experiment (A : Tensor) {x u : Bulk (Probe.law μ p)}
    (hx : x =ᵐ[(Probe.law μ p).toMeasure]
      leftWord e α H (M.identification (tangent h p ha) ξ).val
        (complexVector (D.data.stress (join 0 y) ρ A)))
    (hu : u =ᵐ[(Probe.law μ p).toMeasure]
      rightWord e β K (M.identification (tangent h p ha) η).val m) (s : ℝ) :
    (∫ ω, conj (x (Wick.timeMirror.sample ω)) *
      u (Coupling.shift ((-s) • Diamond.space 0) (tick (β-α) ω)) ∂(Probe.law μ p).toMeasure) =
      experiment D M y ξ η A m ρ H K s := by
  have ht := rightTurn_preserving (tangent h p ha) e α
  have hp := (shift_preserving (tangent h p ha) ((-s) • Diamond.space 0)).comp
    (tick_preserving (tangent h p ha) (β-α))
  unfold experiment
  conv_rhs => rw [← ht.integral_comp (rightTurn_embedding e α)]
  apply integral_congr_ae
  filter_upwards [(Wick.timeMirror.preserving (tangent h p ha)).quasiMeasurePreserving.ae_eq_comp hx,
    hp.quasiMeasurePreserving.ae_eq_comp hu,
    ht.quasiMeasurePreserving.ae
      (Complex.ofRealCLM.coeFn_compLp (D.data.stress (join 0 y) ρ A))] with ω a b c
  simp only [Function.comp_apply, leftWord, rightWord] at a b
  have hl : leftTurn e α (Wick.timeMirror.sample ω) = rightTurn e α ω := by
    rw [leftTurn, Wick.timeMirror_involutive, rightTurn]
  rw [a, b, hl, turned_shift, tick_add, map_mul, starRingEnd_self_apply,
    show -K + -s = -(K+s) by ring, complexVector, c]
  rfl

theorem horizontal (A : Tensor) (H K : ℝ) (hr : 0 < r) (hd : 0 < β-α)
    (hρ : 0 < ρ) (hy : height e (planar y) + 2*ρ ≤ α)
    (hξ : (M.identification (tangent h p ha) ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(α-r) < height (-e) z}) 2 (Probe.law μ p).toMeasure)
    (hη : (M.identification (tangent h p ha) η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | β+r < height e z}) 2 (Probe.law μ p).toMeasure)
    (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm {z | β+r < height e z}] m (Probe.law μ p).toMeasure) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip (β-α)) ∧
      ∀ s : ℝ, F s = experiment D M y ξ η A m ρ H K s := by
  obtain ⟨x,hx,he⟩ := turn_stress D M e y A H hr hρ hy hξ
  obtain ⟨u,hu,hf⟩ := turn_reading M e (tangent h p ha) K hr hη hm hl
  obtain ⟨F,hF,hg⟩ := horizontal_extension (tangent h p ha) M.reconstruction hd hx hu
  exact ⟨F,hF,fun s => (hg s).trans (turn_experiment D M e y A he hf s)⟩

end StressTensor.IsingIII.RealTime.Transverse
end
