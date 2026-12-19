module

public import StressTensor.IsingIII.EvenPair.Net.Main
public import StressTensor.IsingIII.EvenPair.Fourth.Main
import UniqueCFT.Conformal.Magnetic.Difference

/-! The fourth-region argument localizes a single bounded lift in
the union of the two enlarged disks. Its vacuum value and norm bound
are transported to the probability representation simultaneously. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Metric Set UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (D : Records (Probe.law μ p))

variable {P A B : GNS.space R →L[ℂ] GNS.space R} {Z W : ℂ} {r : ℝ}

theorem planeNet_wedgeLocal (hA : A ∈ planeNet M hμ D (ball Z r)) :
    WedgeLocal R (closedBall Z r) A :=
  fun _ _ hs => planeNet_le_wedge M hμ D hs hA

theorem planeNet_union {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V) :
    planeNet M hμ D (U ∪ V) = join (planeNet M hμ D U) (planeNet M hμ D V) := by
  refine le_antisymm (planeNet_generate M hμ D ?_) (join_le.mpr
    ⟨planeNet_mono M hμ D subset_union_left, planeNet_mono M hμ D subset_union_right⟩)
  intro q hq
  rcases hq with hq | hq
  · obtain ⟨t, ht, hs⟩ := Metric.isOpen_iff.mp hu q hq
    exact ⟨t, ht, (planeNet_mono M hμ D hs).trans (le_join_left _ _)⟩
  · obtain ⟨t, ht, hs⟩ := Metric.isOpen_iff.mp hv q hq
    exact ⟨t, ht, (planeNet_mono M hμ D hs).trans (le_join_right _ _)⟩

variable (hP : IsSelfAdjoint P) (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (hL : Generation.Wedge.Lifts R P)
include h hP hv hL

/-- A lift is available for the whole generated algebra, with no
separation assumption on the disks and no change of its norm bound. -/
theorem planeNet_lift_join (hr : 0 < r)
    (hA : A ∈ join (planeNet M hμ D (ball Z r)) (planeNet M hμ D (ball W r))) :
    ∃ T ∈ D.net (ball Z (2*r) ∪ ball W (2*r)), ‖T‖ ≤ ‖A‖ ∧
      T (Entropy.Planar.vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) =
        M.identification hμ (P (A (GNS.vacuum R))) := by
  have ha : WedgePair R (closedBall Z r) (closedBall W r) A :=
    WedgePair.of_join (fun _ hx => planeNet_wedgeLocal M hμ D hx)
      (fun _ hx => planeNet_wedgeLocal M hμ D hx) hA
  obtain ⟨X, hn, _, hx, _, he⟩ := fourth_lift_of_pair h hP hv hL ha
  have hmem : X ∈ planeNet M hμ D (ball Z (2*r) ∪ ball W (2*r)) := by
    have hd : r < 2*r := by rw [two_mul]; exact lt_add_of_pos_right r hr
    apply planeNet_two_disks M hμ D (hr.trans hd) hd hd
    intro q hq
    obtain ⟨δ, hδ, hc⟩ := he q hq
    exact ⟨δ, hδ, VonNeumannAlgebra.mem_commutant_iff.mpr
      (fun C hC => (hc C (planeNet_wedgeLocal M hμ D hC)).symm.eq)⟩
  have hΩ : X (GNS.vacuum R) = P (A (GNS.vacuum R)) := by
    simpa only [hv] using hx (GNS.vacuum R)
  refine ⟨(M.identification hμ).conjStarAlgEquiv X, (mem_represent (M.identification hμ).symm).mp hmem,
    (UniqueCFT.Magnetic.conjugated_norm_le _ _).trans hn, ?_⟩
  rw [← M.identification_vacuum hμ, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, hΩ]

/-- The two magnetic factors keep their given order on the physical vacuum. -/
theorem planeNet_lift (hr : 0 < r) (h₁ : A ∈ planeNet M hμ D (ball Z r))
    (h₂ : B ∈ planeNet M hμ D (ball W r)) :
    ∃ T ∈ D.net (ball Z (2*r) ∪ ball W (2*r)), ‖T‖ ≤ ‖A‖ * ‖B‖ ∧
      T (Entropy.Planar.vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) =
        M.identification hμ (P (A (B (GNS.vacuum R)))) := by
  have hm : A * B ∈ join (planeNet M hμ D (ball Z r)) (planeNet M hμ D (ball W r)) :=
    mul_mem (le_join_left _ _ h₁) (le_join_right _ _ h₂)
  obtain ⟨T, ht, hn, he⟩ := planeNet_lift_join h M hμ D hP hv hL hr hm
  exact ⟨T, ht, hn.trans (norm_mul_le _ _), he⟩

#check @planeNet_wedgeLocal
#print axioms planeNet_wedgeLocal
#check @planeNet_union
#print axioms planeNet_union
#check @planeNet_lift_join
#print axioms planeNet_lift_join
#check @planeNet_lift
#print axioms planeNet_lift

end StressTensor.IsingIII.EvenPair
end
