module

public import UniqueCFT.Conformal.Radial.Coordinate
public import UniqueCFT.Conformal.Radial.Regularity

/-! A radial dilation tested between separated records. Differentiation
takes place at positive time on the common sphere, giving a continuous
bilinear form on the two ambient magnetic spaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {Δ : ℝ} (hs : IsScaleCovariant μ Δ) (b : ℝ)

/-- Negative derivative of the transfer across a logarithmic gap of width b. -/
def slope (F G : Ambient μ) : ℝ :=
  -⟪deriv (S hs) b (shell hs (Real.exp (-b)) F), shell hs 1 G⟫

/-- Both arguments have the ordinary magnetic L² topology. -/
def slopeMap : Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ := by
  let pair : Space μ →L[ℝ] Space μ →L[ℝ] ℝ := innerSL ℝ
  let pull : (Space μ →L[ℝ] ℝ) →L[ℝ] Ambient μ →L[ℝ] ℝ := (shell hs 1).precomp ℝ
  exact -pull.comp (pair.comp ((deriv (S hs) b).comp (shell hs (Real.exp (-b)))))

theorem slopeMap_apply (F G : Ambient μ) : slopeMap hs b F G = slope hs b F G := rfl

theorem slope_continuous :
    Continuous (fun z : Ambient μ × Ambient μ => slope hs b z.1 z.2) :=
  ((slopeMap hs b).continuous.comp continuous_fst).clm_apply continuous_snd

theorem slope_add_left (F F' G : Ambient μ) :
    slope hs b (F + F') G = slope hs b F G + slope hs b F' G :=
  DFunLike.congr_fun (map_add (slopeMap hs b) F F') G

theorem slope_add_right (F G G' : Ambient μ) :
    slope hs b F (G + G') = slope hs b F G + slope hs b F G' :=
  map_add (slopeMap hs b F) G G'

theorem slope_smul_left (c : ℝ) (F G : Ambient μ) :
    slope hs b (c • F) G = c * slope hs b F G :=
  DFunLike.congr_fun (map_smul (slopeMap hs b) c F) G

theorem slope_smul_right (c : ℝ) (F G : Ambient μ) :
    slope hs b F (c • G) = c * slope hs b F G :=
  map_smul (slopeMap hs b F) c G

theorem slope_bound (F G : Ambient μ) :
    |slope hs b F G| ≤ ‖slopeMap hs b‖ * ‖F‖ * ‖G‖ :=
  (slopeMap hs b).le_opNorm₂ F G

end StressTensor.IsingIII.RadialSpin.Odd
end
