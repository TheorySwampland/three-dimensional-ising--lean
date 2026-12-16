module

public import UniqueCFT.Conformal.Modular.Table.RailTests
public import UniqueCFT.Lattice.Planar.Horizontal

/-!
# Actual exterior rail windows

The horizontal disk identification supplies the planar net, all four
compact approximation families, time-slice propagation and removal of
the straight parts of each seam. The explicit inputs below isolate the
remaining compact-seam and finite-charge estimates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Filter TopologicalSpace Geometry.Wedge Geometry.Pulse Pulse
open PulseWord.Algebra QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H} {Ω : H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (C : CutData S) (hJ : Pulse.Reflection S.net Ω)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω)
    {b L : ℝ}

include hμ hd C hJ in
theorem railTests : RailTests S.net b L :=
  RailTests.of_system C (D.plane_local (ν := ν) hμ e hd) hJ

include hc in
theorem railWindows
    (he : ∀ s : Rails b L, s.Guarded → ∃ u v : ℝ, (∀ y, y ∉ Icc u v → s.g y = 0) ∧
      ∀ x ∈ Icc u v, (0,x,s.g x) ∈ S.net.localRegion (S.net.alg (s.channel ∪ s.upper)))
    (once : ∀ {i j : Rails.GuardedPair b L}, i ≤ j → ∃ n, chargeAt Ω (S.net.alg j.val.lower).commutant
      (S.net.alg i.val.lower).commutant (S.net.alg (remote b n)) ≠ ⊤)
    (window : ∀ {i j : Rails.GuardedPair b L}, i ≤ j → ∀ᶠ n in atTop, ∃ R : VonNeumannAlgebra H,
      R ≤ S.net.alg j.val.upper ∧ FiniteInfo Ω R (truncateRail (S.net.alg i.val.lower) (S.net.alg (remote b n))) ∧
      chargeAt Ω R (S.net.alg j.val.upper) (S.net.alg i.val.lower) ≠ ⊤)
    (upper_finite : ∀ {i j : Rails.GuardedPair b L}, i ≤ j →
      chargeAt Ω (S.net.alg i.val.upper) (S.net.alg j.val.upper) (join (S.net.alg i.val.lower) (S.net.alg (tails b L))) ≠ ⊤)
    (lower_finite : ∀ {i j : Rails.GuardedPair b L}, i ≤ j →
      chargeAt Ω (S.net.alg i.val.lower) (S.net.alg j.val.lower) (join (S.net.alg j.val.upper) (S.net.alg (tails b L))) ≠ ⊤) :
    RailWindows Ω ((D.railTests (ν := ν) (b := b) (L := L) hμ e hd C hJ).data C.locality)
      (fun n => S.net.alg (remote b n)) :=
  (D.railTests (ν := ν) hμ e hd C hJ).windows C.locality hc
    (D.rail_rejoin (ν := ν) hμ e hd C he) once window upper_finite lower_finite

end UniqueCFT.Entropy.Planar.Records
end
