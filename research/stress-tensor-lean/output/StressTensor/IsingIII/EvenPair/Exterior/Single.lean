module

public import StressTensor.IsingIII.EvenPair.Exterior.Basic
import Mathlib.Tactic.Linarith

/-! Positive-time waves only see the exterior pairings of a real
reading. A critical single insertion therefore has the same wave
at each admissible smaller radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Exterior

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII StressTensor.IsingIII.EvenPair
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hcf : IsConformalField (Probe.law μ p) Δ)
    {h u t C D : ℝ}

theorem realWave_eq {A B : Ambient (Probe.law μ p)}
    (he : ∀ f ∈ localSpace (Probe.law μ p) (RealTime.above t), ⟪A,f⟫_ℝ = ⟪B,f⟫_ℝ) :
    realWave M hμ t A = realWave M hμ t B := by
  change wave M hμ t (complexVector A) = wave M hμ t (complexVector B)
  apply wave_eq
  intro f hf
  rw [← complexVector_parts f]
  simp only [inner_add_right, inner_smul_right, complexVector_inner,
    he _ (realPart_mem hf), he _ (imagPart_mem hf)]

theorem wave_leg (X : Plane.Place) {d : ℝ} {v : Space (Probe.law μ p)}
    (hv : Mode hcf.1 d v) (hh : 0 < h) (hu : h ≤ u) (ht : u ≤ t) :
    realWave M hμ t (leg hμ hcf.1 d v X h) =
      realWave M hμ t (leg hμ hcf.1 d v X u) := by
  apply realWave_eq
  intro f hf
  exact RadialSpin.Odd.insert_pair hμ hcf hv hh hu
    (localSpace_mono _ (above_subset X ht) hf)

theorem wave_single (X : Plane.Place) (hu : 0 < u) (hut : u ≤ t/4)
    (b : level hcf.1 (2*Δ)) :
    realWave M hμ t (leg hμ hcf.1 (2*Δ) b.val X u) =
      singleWave M hμ hcf.1 X b t :=
  wave_leg M hμ hcf X ((mem_level_iff hμ hcf).mp b.property) hu hut
    (by linarith only [hu, hut])

#check @realWave_eq
#print axioms realWave_eq
#check @wave_leg
#print axioms wave_leg
#check @wave_single
#print axioms wave_single

end StressTensor.IsingIII.EvenPair.Exterior
end
