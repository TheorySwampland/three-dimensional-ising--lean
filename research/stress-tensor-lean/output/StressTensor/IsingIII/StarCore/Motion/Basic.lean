module

public import StressTensor.IsingIII.DoubleCone.Region.Domain
public import StressTensor.IsingIII.StarCore.Transport.Main
public import UniqueCFT.Conformal.Spectrum.Boost
public import UniqueCFT.Conformal.Spectrum.RotationAction

/-! Double cones obtained by finite spacetime motions, and transport of
the simultaneous core by a relabeling of real magnetic tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D

/-- A boost along the image of the first spatial axis under the rotation. -/
def directionalBoost (a : Circle) (s : ℝ) : Point 2 ≃L[ℝ] Point 2 :=
  ((SpatialRotation.physical a⁻¹).trans (Diamond.boostEquiv 0 s)).trans
    (SpatialRotation.physical a)

/-- The generated regions include all translates of arbitrary positive
dilates of the standard cone in any proper orthochronous Lorentz frame. -/
inductive ConeImage : Set (Point 2) → Prop where
  | cone : ConeImage DoubleCone.cone
  | translate {O} (h : ConeImage O) (p : Point 2) : ConeImage ((fun x => x + p) '' O)
  | dilate {O} (h : ConeImage O) (r : ℝ) (hr : 0 < r) :
      ConeImage ((fun x : Point 2 => r • x) '' O)
  | rotate {O} (h : ConeImage O) (a : Circle) : ConeImage (SpatialRotation.physical a '' O)
  | boost {O} (h : ConeImage O) (a : Circle) (s : ℝ) : ConeImage (directionalBoost a s '' O)
  | lorentz {O} (h : ConeImage O) (L : Matrix (Fin 3) (Fin 3) ℝ)
      (hL : Minkowski.IsProperOrthochronous L) : ConeImage (L.mulVec '' O)

/-- A relabeling respects reversal of each word. Apply the inverse
unitary to pull the core back from the original region. -/
theorem HasPairCore.relabel {R : WightmanFamily 2} {O P : Set (Point 2)}
    (h : HasPairCore R O) {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R} {σ : RealTest ≃ RealTest}
    (hr : Edge.Relabel R V σ)
    (hs : ∀ f, Edge.Supported O f ↔ Edge.Supported P (σ f)) : HasPairCore R P := by
  have hi (f : RealTest) : Edge.Supported P f ↔ Edge.Supported O (σ.symm f) := by
    simpa only [Equiv.apply_symm_apply] using (hs (σ.symm f)).symm
  refine h.pullback V.symm (hr.symm []) (hr.symm.localAlg hi).le ?_
  intro u hu
  refine ⟨u.map σ, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact (hs g).mp (hu g hg)
  · rw [← hr u, V.symm_apply_apply]
  · rw [← List.map_reverse, ← hr u.reverse, V.symm_apply_apply]

end StressTensor.IsingIII.StarCore
end
