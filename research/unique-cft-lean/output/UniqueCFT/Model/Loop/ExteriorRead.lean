module

public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Lattice.Curve.ReadTail
public import UniqueCFT.Entropy.Curve.Truncation
public import UniqueCFT.Entropy.Curve.Common
public import UniqueCFT.Conformal.FiniteChain.GNS

/-! A further classical record against a complete, unbounded quantum
exterior of the physical net. The only transfer used is the one for
bounded quantum windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open Spectrum Set Metric Filter Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a N : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {P X T : Set ℂ}

theorem exteriorRead_converges (hN : Tendsto N atTop atTop)
    (hp : Window P) (hx : Window X) (ht : Window T)
    (hd : Disjoint P (T ∪ X)) (hg : Disjoint T X) (op : IsOpen P) (ot : IsOpen T)
    (cp : CurveCover (frontier P)) (ct : CurveCover (frontier T))
    (hf : CurveCover (frontier (P ∪ T ∪ X)))
    (h : ∀ᶠ j : ℕ in atTop, Converges (fun n =>
      readReading (Pinned.regionProfile (planeLaw ν)) (N n) P
        (ball 0 (j:ℝ) \ closure (P ∪ T ∪ X)) T)
      (chargeAt (vacuum R) (diagonal hμ hR P) (join (diagonal hμ hR P) (diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (ball 0 (j:ℝ) \ closure (P ∪ T ∪ X))))) :
    Converges (fun n => exteriorRead (Pinned.regionProfile (planeLaw ν)) (N n) P X T)
      (chargeAt (vacuum R) (diagonal hμ hR P) (join (diagonal hμ hR P) (diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (closure (P ∪ T ∪ X))ᶜ)) := by
  have hm := completed_local hμ hR
  have ha : Disjoint (P ∪ T) (closure (P ∪ T ∪ X))ᶜ :=
    disjoint_left.mpr fun _ hp he => he (subset_closure (.inl hp))
  have hj := (hm.locality ha).mono
    (PulseWord.Algebra.join_le.mpr
      ⟨(diagonal_le hμ hR op cp).trans (hm.isotone subset_union_left),
       (diagonal_le hμ hR ot ct).trans (hm.isotone subset_union_right)⟩) le_rfl
  have hs := tendsto_charge_exterior (vacuum_information R).recovery hm
    (Entropy.Isolated.planeNet_openLimit _) (P ∪ T ∪ X) (le_join_left _ _) hj
  refine Converges.of_truncation hs h ?_
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (exteriorRead_approx ν hp hx ht hd hg hf he)] with j hj
  exact (hN.eventually (eventually_ge_atTop 1)).mono fun _ hn => hj _ hn

end UniqueCFT.GNS
end
