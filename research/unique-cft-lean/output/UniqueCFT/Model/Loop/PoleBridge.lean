module

public import UniqueCFT.Model.Loop.PoleMotion
public import UniqueCFT.Model.Loop.LocalBridge

/-! Use the finite cut on the inverted geometry, then carry its
conditional fee back to the original measurement. No transformation
of a lattice law is involved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Geometry.Kelvin Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar GNS.Spectrum
open Entropy.Sweep.Inner.Saturation Entropy.PulseWord.Algebra Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α w : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B E T D : Set ℂ} {c : ℂ}

theorem bridge_pole (h : FixedArmLimit hμ hR α t)
    (hD : PlanePartition B P D) (hw : Curve.Windows B P E)
    (hc : c ∉ closure (B ∪ P ∪ E)) (ho : IsOpen T) (hd : Disjoint T (B ∪ P ∪ E))
    (he : (GNS.mixed hμ hR D P).commutant = GNS.mixed hμ hR B P)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w
      (punctured c P) (punctured c B) (punctured c E) (punctured c T)) :
    chargeAt (GNS.vacuum R) (GNS.mixed hμ hR B P) (GNS.mixed hμ hR (B ∪ T) P)
      (planeNet (completedGround hμ hR).net E) ≠ ⊤ := by
  obtain ⟨_,hs⟩ := h.scale
  obtain ⟨u,hu⟩ := GNS.pole_motion hμ hR hs c
  have hP : c ∉ closure P := fun z =>
    hc (closure_mono (subset_union_right.trans subset_union_left) z)
  have hB : c ∉ closure B := fun z =>
    hc (closure_mono (subset_union_left.trans subset_union_left) z)
  have cp := punctured_cover hw.left hw.left_bound hP hD.center_curve
  have cb := punctured_cover hw.base hw.base_bound hB hD.left_curve
  have he' := hu.exact hD.center_curve cp hD.left hD.right
    (disjoint_union_right.mpr ⟨hD.left_right.symm,hD.center_right.symm⟩) he
  have hw' := punctured_windows hw hc
  have hupper := h.mixed_upper_exact hw'.left hw'.left_bound cp hw'.base hw'.base_bound cb
    hw'.base_left.symm he'
  have hd' := punctured_disjoint c hd
  rw [punctured_union,punctured_union] at hd'
  rw [← hu.fee hD.center_curve cp hw.base ho hw.right]
  exact h.bridge_outside hw' cp (punctured_open c ho) hd' hupper ht

end UniqueCFT.FixedArmLimit
end
