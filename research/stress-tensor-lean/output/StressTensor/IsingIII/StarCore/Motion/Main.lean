module

public import StressTensor.IsingIII.StarCore.Motion.Lorentz
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import UniqueCFT.Conformal.Spectrum.Translation
public import UniqueCFT.Conformal.Spectrum.Dilation

/-! Transport of the magnetic pair core along arbitrary finite motions of
a double cone. Only the dilation step uses the magnetic scaling limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {O : Set (Point 2)}

theorem HasPairCore.translate (hO : HasPairCore R O) (p : Point 2) :
    HasPairCore R ((fun x => x + p) '' O) :=
  hO.relabel (Edge.translation_relabel R p) fun f =>
    Edge.supported_precompose (Homeomorph.addRight p)
      (f := f) (f' := Edge.translateLetter p f) (fun _ => rfl)

theorem HasPairCore.dilate (hO : HasPairCore R O) (h : IsMagneticCFTLimit ν z μ R Δ)
    (r : ℝ) (hr : 0 < r) : HasPairCore R ((fun x : Point 2 => r • x) '' O) := by
  have he : Edge.Relabel R (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r)
      (Edge.scaleLetter Δ (Real.log r)) :=
    Diamond.scaleGroup_vector h.2.1.reconstruction h.2.2.1.1 _
  apply hO.relabel he
  intro f
  change Edge.Supported O f ↔
    Edge.Supported ((fun x => r • x) '' O) (Diamond.scaleTest Δ (Real.log r) f)
  simpa only [Real.exp_log hr] using Edge.supported_scaleTest Δ (Real.log r) O f

theorem HasPairCore.rotate (hO : HasPairCore R O) (a : Circle) :
    HasPairCore R (SpatialRotation.physical a '' O) :=
  hO.relabel (SpatialRotation.relabel R a) fun f =>
    Edge.supported_precompose (SpatialRotation.physical a).toHomeomorph
      (f := f) (f' := SpatialRotation.letter a f) (fun _ => rfl)

theorem HasPairCore.axisBoost (hO : HasPairCore R O) (j : Fin 2) (s : ℝ) :
    HasPairCore R (Diamond.boostEquiv j s '' O) :=
  hO.relabel (Edge.boost_relabel R j s) fun f =>
    Edge.supported_precompose (Diamond.boostEquiv j s).toHomeomorph
      (Diamond.boostTest_apply j s f)

theorem HasPairCore.boost (hO : HasPairCore R O) (a : Circle) (s : ℝ) :
    HasPairCore R (directionalBoost a s '' O) := by
  have hb := ((hO.rotate a⁻¹).axisBoost 0 s).rotate a
  rw [Set.image_image, Set.image_image] at hb
  exact hb

/-- Pass from the standard magnetic core to the core in every generated
region, keeping the original reconstruction throughout. -/
theorem HasPairCore.coneImage (h₀ : HasPairCore R DoubleCone.cone)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hO : ConeImage O) : HasPairCore R O := by
  induction hO with
  | cone => exact h₀
  | translate _ p ih => exact ih.translate p
  | dilate _ r hr ih => exact ih.dilate h r hr
  | rotate _ a ih => exact ih.rotate a
  | boost _ a s ih => exact ih.boost a s
  | lorentz _ L hL ih => exact ih.lorentz L hL

theorem ConeImage.affine (p : Point 2) (r : ℝ) (hr : 0 < r)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : Minkowski.IsProperOrthochronous L) :
    ConeImage ((fun x => p + r • L.mulVec x) '' DoubleCone.cone) := by
  have ht := ((ConeImage.cone.lorentz L hL).dilate r hr).translate p
  rw [Set.image_image, Set.image_image] at ht
  simpa only [add_comm p] using ht

/-- An arbitrary center, radius and proper orthochronous frame. -/
theorem HasPairCore.doubleCone (h₀ : HasPairCore R DoubleCone.cone)
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : Point 2) (r : ℝ) (hr : 0 < r)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : Minkowski.IsProperOrthochronous L) :
    HasPairCore R ((fun x => p + r • L.mulVec x) '' DoubleCone.cone) :=
  h₀.coneImage h (ConeImage.affine p r hr L hL)

end StressTensor.IsingIII.StarCore
end
