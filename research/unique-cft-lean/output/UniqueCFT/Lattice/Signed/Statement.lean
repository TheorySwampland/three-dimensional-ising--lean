module

public import UniqueCFT.Lattice.Mirror.Infinite
public import UniqueCFT.Entropy.State

/-!
# The signed magnetic channel

The pivot uses the two all-positive boundary patterns. The final
determinant concerns any four local real readings, with their original
first absolute moments and with no parity assumption.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Entropy IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

def plusPattern (U : Finset Site) : Pattern U := fun _ => true

def oddBias (ν : CriticalState) {U V : Finset Site} (u : Pattern U) (v : Pattern V) : ℝ :=
  (ν.val.toMeasure.real (cylinder u ∩ cylinder v) -
    ν.val.toMeasure.real (cylinder u ∩ cylinder (fun i => !v i))) /
    (2 * ν.val.toMeasure.real (cylinder u) * ν.val.toMeasure.real (cylinder v))

def SignedPivot (ν : CriticalState) : Prop :=
  ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
      (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
    ∀ (u : Pattern U) (v : Pattern V),
      |oddBias ν u v * oddBias ν (plusPattern U) (plusPattern V) -
       oddBias ν u (plusPattern V) * oddBias ν (plusPattern U) v| ≤
        C * ((r:ℝ)/R)^ζ * (density ν R / density ν r)

def spinCov (ν : CriticalState) (F H : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ, F σ * H σ ∂ν.val.toMeasure) -
    (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, H σ ∂ν.val.toMeasure)

def SignedDeterminant (ν : CriticalState) : Prop :=
  ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
      (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
    ∀ F G H J : SpinConfiguration → ℝ,
      SpinLocal U F → SpinLocal U G → SpinLocal V H → SpinLocal V J →
      |spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H| ≤
        C * ((r:ℝ)/R)^ζ * (density ν R / density ν r) *
        (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) *
        (∫ σ, |H σ| ∂ν.val.toMeasure) * (∫ σ, |J σ| ∂ν.val.toMeasure)

end UniqueCFT.Mixing
end
