module

public import UniqueCFT.Model.Loop.Increment
public import UniqueCFT.Model.Loop.OpeningCost

/-! Interface conventions do not affect either the complete quantum
arms or their reading with a fixed classical prior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open Set Real MeasureTheory
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {X Y P B U V T : Set ℂ}

namespace Entropy.Sweep.Curve.OffSeam

theorem ae_eq (he : OffSeam X Y) : X =ᵐ[volume] Y :=
  ae_eq_set.mpr ⟨he.small.volume_zero,he.symm.small.volume_zero⟩

theorem remove (ht : Region T) (hi : T ⊆ X) : OffSeam ((X \ closure T) ∪ T) X := by
  refine ⟨frontier T,ht.curve,?_⟩
  intro z hz
  constructor
  · exact fun he => he.elim (fun hx => hx.1) (fun h => hi h)
  intro hx
  by_cases h : z ∈ T
  · exact .inr h
  exact .inl ⟨hx,fun hc => hz ⟨hc,fun hm => h (interior_subset hm)⟩⟩

theorem pin_eq (hw : RecordedWindows P B U V) (hw' : RecordedWindows P B X Y)
    (hu : OffSeam U X) (hv : OffSeam V Y) (S : Finset Site → Finset Site → ℝ)
    {N : ℝ} (hN : 0 < N) :
    pinReading S N P B U V = pinReading S N P B X Y := by
  apply integral_congr_ae
  filter_upwards [scaled_sites hN hw.left.window hw'.left.window hu.ae_eq,
    scaled_sites hN hw.right.window hw'.right.window hv.ae_eq] with ω hx hy
  unfold pinSample sample
  rw [hx,hy]

end Entropy.Sweep.Curve.OffSeam

namespace GNS

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem off_seam_recorded (ho : IsOpen X) (hu : IsOpen U) (he : OffSeam X U)
    (hx : exactRecorded hμ hR U P) : exactRecorded hμ hR X P := by
  rw [exactRecorded,MixedExact,closure_union,he.closure_eq ho hu,← closure_union,
    off_seam hμ hR ho hu he]
  exact hx

theorem pin_congr (hw : RecordedWindows P B U V) (hw' : RecordedWindows P B X Y)
    (hu : OffSeam U X) (hv : OffSeam V Y) (ht : pinTransfer hμ hR t P B U V) :
    pinTransfer hμ hR t P B X Y := by
  rw [pin_limit hμ hR hw] at ht
  rw [pin_limit hμ hR hw']
  refine ht.congr (.of_forall fun _ => OffSeam.pin_eq hw hw' hu hv _ (exp_pos _)) ?_
  rw [mixed_union hμ hR hw.base.isOpen hw.left.isOpen,
    mixed_union hμ hR hw.base.isOpen hw'.left.isOpen,
    off_seam hμ hR hw.left.isOpen hw'.left.isOpen hu,
    off_seam hμ hR hw.right.isOpen hw'.right.isOpen hv]

end GNS
end UniqueCFT
end
