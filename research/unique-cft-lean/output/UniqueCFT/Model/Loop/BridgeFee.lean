module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Entropy.Curve.CommonLimit
public import UniqueCFT.Model.Loop.RecordLower
public import UniqueCFT.Lattice.Curve.BridgeExterior

/-! A finite decomposition at good radii gives a finite charge on the
actual field. No pointwise upper convergence of auxiliary lattice
contacts is used outside the finite collection of terminal disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open Entropy.Sweep.Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Filter
open scoped ENNReal

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α w : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B U V : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem bridge_fee (hw : Curve.Windows B U V)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) B)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w ∅ B U V) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) B U V ≠ ⊤ := by
  obtain ⟨C,_,hc⟩ := ht.uniform_exterior window_empty hw.base_window hw.gap
  have hl := (h.curve_lower_of_exact hw he).cost (planeEntropy_submodular ν)
    (fun _ => exp_pos _) hw
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hl.bound (x := w*C) ?_)
  filter_upwards [hc] with n hn
  have hu := hn hw.left_window hw.right_window Subset.rfl Subset.rfl
  rw [Curve.pinReading_empty _ (exp_pos _) hw.base_window hw.left_window hw.right_window,
    show Pinned.regionProfile (planeLaw ν) ∅ = planeEntropy ν by
      funext A; rw [Pinned.regionProfile_unpinned]; rfl] at hu
  exact hu

theorem bridge_pin_fee (hw : Curve.Windows B U V) (hp : IsOpen P)
    (hp' : Bornology.IsBounded P) (hc : Narrow.CurveCover (frontier P))
    (hd : Disjoint P (B ∪ U ∪ V))
    (hu : Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w P B U V) :
    chargeAt (GNS.vacuum R) (GNS.mixed hμ hR B P) (GNS.mixed hμ hR (B ∪ U) P)
      (planeNet (completedGround hμ hR).net V) ≠ ⊤ := by
  obtain ⟨C,_,hk⟩ := ht.uniform_exterior ⟨hp.measurableSet,hp'⟩ hw.base_window hw.gap
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((h.pin_lower hw hp hp' hc hd hu).bound
    (x := w*C) (hk.mono fun _ hn => hn hw.left_window hw.right_window Subset.rfl Subset.rfl))

end FixedArmLimit
end UniqueCFT
end
