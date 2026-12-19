module

public import StressTensor.IsingIII.EvenPair.Mode
import StressTensor.IsingIII.RadialSpin.Intrinsic.Shift.Product
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! The quarter-radius insertion lies below the measuring plane.
After translation and normalization its profile is independent of
the positive height. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open RadialSpin.Odd (insertAt insert_place insert_inside)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

theorem leg_below (d : ℝ) (u : Space (Probe.law μ p)) (X : Plane.Place)
    {t : ℝ} (ht : 0 < t) :
    leg hμ hs d u X (t/4) ∈ localSpace (Probe.law μ p) (RealTime.below t) := by
  have hr : 0 < t/4 := by linarith
  refine localSpace_mono _ ?_ (insert_inside hμ hs d u (Plane.join 0 X) hr)
  intro y hy
  change radius (y - Plane.join 0 X) < t/4 at hy
  have h := (norm_le_pi_norm (y - Plane.join 0 X) 0).trans_lt
    ((norm_le_euclidean_radius _).trans_lt hy)
  rw [Real.norm_eq_abs, Pi.sub_apply, Plane.join_zero, sub_zero] at h
  exact (le_abs_self _).trans_lt (h.trans (by linarith : t/4 < t))

theorem leg_normalize (d : ℝ) (u : Space (Probe.law μ p)) (X : Plane.Place)
    {t : ℝ} (ht : 0 < t) :
    t^d • shiftLp hμ ((-t) • Diamond.time) (leg hμ hs d u X (t/4)) =
      place hμ hs (Plane.join 0 X) t (insertAt hμ hs d u (-Diamond.time) (1/4)) := by
  rw [leg, RadialSpin.Intrinsic.shift_insert, insert_place hμ hs _ _ _ _ ht (by norm_num),
    mul_one_div, neg_smul, smul_neg, add_comm]

#check @leg_below
#print axioms leg_below
#check @leg_normalize
#print axioms leg_normalize

end StressTensor.IsingIII.EvenPair
end
