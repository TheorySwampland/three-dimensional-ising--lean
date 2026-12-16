module

public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Lattice.Planar.Curve

/-! Splitting a physical observable across a finite-variation seam.
The argument uses local generation on every compact patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra
open Geometry.Wedge Set Metric Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A U V : Set ℂ}

theorem curve_join (ha : IsOpen A) (hu : IsOpen U) (hv : IsOpen V)
    (hi : U ⊆ A) (hj : V ⊆ A) (hc : Narrow.CurveCover (A \ (U ∪ V))) :
    planeNet (completedGround hμ hR).net A =
      join (planeNet (completedGround hμ hR).net U) (planeNet (completedGround hμ hR).net V) := by
  let D := canonical (ν := ν) hμ
  rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,D.openNet_eq ha,D.openNet_eq hu,D.openNet_eq hv,← represent_join]
  apply congrArg
  refine le_antisymm ?_ (PulseWord.Algebra.join_le.mpr ⟨D.isotone hi,D.isotone hj⟩)
  apply D.net_le_of_curve (Coupling.locallyGenerated (ν := ν) hμ) hc
  intro z hz
  have h : z ∈ U ∪ V := by_contra fun hn => hz.2 ⟨hz.1,hn⟩
  rcases h with h|h
  · obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hu z h
    exact ⟨d,hd,(D.isotone hs).trans (le_join_left _ _)⟩
  · obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hv z h
    exact ⟨d,hd,(D.isotone hs).trans (le_join_right _ _)⟩

theorem split_curve (ha : IsOpen A) (hu : IsOpen U) (hi : U ⊆ A)
    (hc : Narrow.CurveCover (frontier U)) :
    planeNet (completedGround hμ hR).net A = join (planeNet (completedGround hμ hR).net U)
      (planeNet (completedGround hμ hR).net (A \ closure U)) := by
  apply curve_join hμ hR ha hu (ha.sdiff isClosed_closure) hi sdiff_subset
  apply hc.mono
  exact fun _ hx => ⟨by_contra fun h => hx.2 (.inr ⟨hx.1,h⟩),
    fun h => hx.2 (.inl (interior_subset h))⟩

end UniqueCFT.GNS
end
