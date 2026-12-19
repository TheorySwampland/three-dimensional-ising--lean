module

public import StressTensor.IsingIII.StarCore.Chart
public import StressTensor.IsingIII.StarCore.Interval.Main
public import StressTensor.IsingIII.StarCore.Transport.Spectral

/-! Wedge charts for double cones. A single magnetic chart suffices
for all Lorentz frames and all chronological intervals. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open UniqueCFT.Geometry.Wedge (Motion conjugate_mul conjugate_inv)
open DoubleCone (cone ActsOnWords)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {O P : Set (Point 2)} {U V : Motion (GNS.space R)}

theorem chart_of_words (h : IsMagneticCFTLimit ν z μ R Δ) (hv : ActsOnWords Δ V) :
    WedgeChart R cone V :=
  ⟨hv.vacuum, (hv.original_algebra h).trans (wedge_alg R)⟩

theorem WedgeChart.relabel {σ : RealTest ≃ RealTest} (hu : WedgeChart R O U)
    (hr : Edge.Relabel R V σ) (hs : ∀ f, Edge.Supported O f ↔ Edge.Supported P (σ f)) :
    WedgeChart R P (U * V⁻¹) := by
  constructor
  · change U (V.symm (GNS.vacuum R)) = _
    rw [show V.symm (GNS.vacuum R) = GNS.vacuum R from hr.symm [], hu.vacuum]
  · rw [conjugate_mul, ← hr.localAlg hs, conjugate_inv, hu.algebra]

private theorem move_chart {σ : RealTest ≃ RealTest}
    (ho : ∃ U, WedgeChart R O U)
    (hr : Edge.Relabel R V σ) (hs : ∀ f, Edge.Supported O f ↔ Edge.Supported P (σ f)) :
    ∃ U, WedgeChart R P U := by
  obtain ⟨U,hU⟩ := ho
  exact ⟨_, hU.relabel hr hs⟩

private theorem rotate_chart (ho : ∃ U, WedgeChart R O U) (a : Circle) :
    ∃ U, WedgeChart R (SpatialRotation.physical a '' O) U :=
  move_chart ho (SpatialRotation.relabel R a) fun f =>
    Edge.supported_precompose (SpatialRotation.physical a).toHomeomorph
      (f := f) (f' := SpatialRotation.letter a f) (fun _ => rfl)

private theorem boost_chart (ho : ∃ U, WedgeChart R O U) (s : ℝ) :
    ∃ U, WedgeChart R (Diamond.boostEquiv 0 s '' O) U :=
  move_chart ho (Edge.boost_relabel R 0 s) fun f =>
    Edge.supported_precompose (Diamond.boostEquiv 0 s).toHomeomorph
      (Diamond.boostTest_apply 0 s f)

/-- The transported half-turn description is available in every generated
region as soon as the original chart acts on local magnetic words. -/
theorem ConeImage.wedgeChart (hO : ConeImage O) (h : IsMagneticCFTLimit ν z μ R Δ)
    (hv : ActsOnWords Δ V) : ∃ U, WedgeChart R O U := by
  induction hO with
  | cone => exact ⟨V, chart_of_words h hv⟩
  | translate _ p ih =>
    exact move_chart ih (Edge.translation_relabel R p) fun f =>
      Edge.supported_precompose (Homeomorph.addRight p)
        (f := f) (f' := Edge.translateLetter p f) (fun _ => rfl)
  | @dilate Q _ r hr ih =>
    have he : Edge.Relabel R (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r)
        (Edge.scaleLetter Δ (Real.log r)) :=
      Diamond.scaleGroup_vector h.2.1.reconstruction h.2.2.1.1 _
    refine move_chart ih he ?_
    intro f
    change Edge.Supported Q f ↔
      Edge.Supported ((fun x => r • x) '' Q) (Diamond.scaleTest Δ (Real.log r) f)
    simpa only [Real.exp_log hr] using Edge.supported_scaleTest Δ (Real.log r) Q f
  | rotate _ a ih => exact rotate_chart ih a
  | boost _ a s ih =>
    have hb := rotate_chart (boost_chart (rotate_chart ih a⁻¹) s) a
    rw [Set.image_image, Set.image_image] at hb
    exact hb
  | lorentz _ L hL ih =>
    exact move_chart ih (LorentzMotion.relabel R hL) fun f =>
      Edge.supported_precompose (LorentzMotion.physical hL).toHomeomorph
        (f := f) (f' := LorentzMotion.letter hL f) (fun _ => rfl)

end StressTensor.IsingIII.StarCore
end
