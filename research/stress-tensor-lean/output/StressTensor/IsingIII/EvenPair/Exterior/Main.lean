module

public import StressTensor.IsingIII.EvenPair.Exterior.Single
public import StressTensor.IsingIII.EvenPair.Exterior.Pair

/-! Equality of the positive-time waves of the original joint reading
and its two separately projected shell readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Exterior

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII StressTensor.IsingIII.EvenPair
open scoped Topology InnerProductSpace
open StressTensor.IsingIII.EvenPair.Tensor (Comparison)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hcf : IsConformalField (Probe.law μ p) Δ)
    {h u t C D : ℝ}

include hcf in
theorem wave_act (X Y : Plane.Place) (hh : 0 < h) (hu : h ≤ u)
    (hxy : 4*u < dist X Y) (ht : u < t)
    (c : Comparison (Probe.law μ p) (insideAt (Plane.join 0 X) h)
      (insideAt (Plane.join 0 Y) h) C)
    (b : Comparison (Probe.law μ p) (insideAt (Plane.join 0 X) u)
      (insideAt (Plane.join 0 Y) u) D)
    (w : localSpace (Probe.law μ p) (insideAt (Plane.join 0 X) h ∪ insideAt (Plane.join 0 Y) h)) :
    realWave M hμ t (c.act b (shellMap (Probe.law μ p) X h u)
      (shellMap (Probe.law μ p) Y h u) w).val = realWave M hμ t w.val := by
  apply realWave_eq
  intro Z hZ
  rw [real_inner_comm Z _, real_inner_comm Z w.val]
  exact act_pairing hμ hcf X Y hh hu hxy c b w (above_subset X ht.le) (above_subset Y ht.le) hZ

#check @wave_act
#print axioms wave_act
#check @wave_single
#print axioms wave_single

end StressTensor.IsingIII.EvenPair.Exterior
end
