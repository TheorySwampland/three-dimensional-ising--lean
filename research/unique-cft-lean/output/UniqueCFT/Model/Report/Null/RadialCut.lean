module

public import UniqueCFT.Model.Report.Null.LevelAnnulus
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut

/-! The common radial cutoff depends on the Euclidean square
length, hence every coordinate reflection preserves its shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity _root_.UniqueCFT.Radial
open Rigidity.Profile (radialCut radialCut_cutoff)
open scoped TensorProduct

theorem radialCut_mirror (y z : Point 2) : radialCut ((mirror y).motion z) = radialCut z := by
  have he (x : Point 2) : radialCut x = Real.smoothTransition (4 - sqLength x) := by
    simp only [radialCut,sqLength,dotProduct,pow_two]
  rw [he,he,mirror_sqLength]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

theorem level_annulus_radial (f : Profile.Vector → A ⊗[ℝ] ↥(level hcf.1 d))
    (hs : ∀ z, z ≠ 0 → (levelSpin hμ hcf d).baseChange A (f z) = f z)
    (ha : ∀ i z, z ≠ 0 → (levelReflect hμ hcf d (axis i)).baseChange A (f z) =
      f ((mirror (axis i)).motion z))
    (he : ∀ i j, i ≠ j → ∀ z, z ≠ 0 →
      (levelReflect hμ hcf d (axis j-axis i)).baseChange A (f z) =
        f ((mirror (axis j-axis i)).motion z)) (t : ℝ) :
    let _ := finite_level hμ hcf.1 d
    shellContinuous (A := A) (H := level hcf.1 d) f →
    levelInclude hμ hcf A d
      (levelProject hμ hcf A d (shell (A := A) (H := level hcf.1 d) radialCut f t)) =
      shell (A := A) (H := level hcf.1 d) radialCut f t :=
  level_annulus (A := A) (d := d) hμ hcf f radialCut_cutoff (fun i => radialCut_mirror (axis i))
    (fun i j _ => radialCut_mirror (axis j-axis i)) hs ha he t

end UniqueCFT.Report.Null
end
