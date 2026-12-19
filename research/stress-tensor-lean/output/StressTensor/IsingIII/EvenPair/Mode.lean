module

public import StressTensor.IsingIII.EvenPair.Wave
public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import StressTensor.Joint.Probe.Product
public import UniqueCFT.Conformal.Radial.Level

/-! The single-end and two-end terms of total degree twice the magnetic
dimension. Both are projected to the same physical plane at positive
time. The product uses disjoint spherical representatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open RadialSpin.Odd (insertAt)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

def realWave (t : ℝ) : Ambient (Probe.law μ p) →L[ℝ] GNS.space R :=
  ((wave M hμ t).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLpL 2 (Probe.law μ p).toMeasure)

/-- A homogeneous insertion at a point on the initial plane. -/
def leg (d : ℝ) (v : Space (Probe.law μ p)) (X : Plane.Place) (r : ℝ) :
    Ambient (Probe.law μ p) :=
  insertAt hμ hs d v (Plane.join 0 X) r

def pairLeg (m : Space (Probe.law μ p)) (X Y : Plane.Place) (r : ℝ) :
    Ambient (Probe.law μ p) :=
  Joint.Probe.packet (μ := Probe.law μ p) (leg hμ hs Δ m X r) (leg hμ hs Δ m Y r)

def legRadius (X Y : Plane.Place) (t : ℝ) : ℝ := min (t/4) (dist X Y / 8)

/-- A whole time family, linear in the possible critical single-end mode. -/
def singleWave (X : Plane.Place) : level hs (2*Δ) →ₗ[ℝ] (ℝ → GNS.space R) where
  toFun b t := realWave M hμ t (leg hμ hs (2*Δ) b.val X (t/4))
  map_add' b c := by
    funext t
    simp only [Pi.add_apply, leg, insertAt, Submodule.coe_add, map_add, smul_add]
  map_smul' c b := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, leg, insertAt, Submodule.coe_smul_of_tower,
      map_smul]
    rw [smul_comm]

def doubleWave (m : Space (Probe.law μ p)) (X Y : Plane.Place) (t : ℝ) :
    GNS.space R :=
  realWave M hμ t (pairLeg hμ hs m X Y (legRadius X Y t))

/-- Real and imaginary parts have independent real coefficients. -/
def complexSingle (X : Plane.Place) :
    (level hs (2*Δ) × level hs (2*Δ)) →ₗ[ℝ] (ℝ → GNS.space R) :=
  (singleWave M hμ hs X).comp (LinearMap.fst ℝ _ _) +
    Complex.I • (singleWave M hμ hs X).comp (LinearMap.snd ℝ _ _)

#check @realWave
#print axioms realWave
#check @leg
#print axioms leg
#check @pairLeg
#print axioms pairLeg
#check @legRadius
#print axioms legRadius
#check @singleWave
#print axioms singleWave
#check @doubleWave
#print axioms doubleWave
#check @complexSingle
#print axioms complexSingle

end StressTensor.IsingIII.EvenPair
end
