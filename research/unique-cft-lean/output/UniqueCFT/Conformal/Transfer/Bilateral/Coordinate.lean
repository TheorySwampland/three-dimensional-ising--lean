module

public import UniqueCFT.Conformal.Transfer.Bilateral.Sesquilinear
public import UniqueCFT.Conformal.Transfer.HeatProxy

/-! A real bilateral replacement for each matrix coordinate gives one
complex replacement, independent of the two bounded exterior tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Entropy Entropy.Kosaki Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick
open scoped InnerProductSpace

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {V : Set (QFTInfra.Foundation.Point 2)}
    {T : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure}
    {w v : Lp ℝ 2 μ.toMeasure}

abbrev projectReal (μ : FieldLaw) :=
  (UniqueCFT.Transfer.germSpace μ Set.univ).orthogonalProjectionOnto

abbrev projectComplex (μ : FieldLaw) := (plane μ).orthogonalProjectionOnto

def RealInsertion (V : Set (QFTInfra.Foundation.Point 2))
    (A : Single.Plane μ →L[ℝ] Single.Plane μ) (w : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∀ F ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ C) →
    ∀ G ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |G ω| ≤ C) →
    ⟪projectReal μ F,A (projectReal μ G)⟫_ℝ =
      ∫ ω, F ω * w ω * G (timeMirror.sample ω) ∂μ.toMeasure

def Insertion (V : Set (QFTInfra.Foundation.Point 2))
    (T : Planar.Space globalGerm μ.toMeasure →L[ℂ] Planar.Space globalGerm μ.toMeasure)
    (w : Lp ℂ 2 μ.toMeasure) : Prop :=
  ∀ F ∈ lpMeas ℂ ℂ (localField V) 2 μ.toMeasure, bounded F →
    ∀ G ∈ lpMeas ℂ ℂ (localField V) 2 μ.toMeasure, bounded G →
    ⟪projectComplex μ F,T (projectComplex μ G)⟫_ℂ = pair timeMirror.sample F w G

theorem project_complexVector (F : Lp ℝ 2 μ.toMeasure) :
    projectComplex μ (complexVector F) = (magnetic μ).lift (projectReal μ F) :=
  Subtype.ext (complexVector_project (m := globalGerm) F)

theorem project_parts (F : Lp ℂ 2 μ.toMeasure) :
    projectComplex μ F =
      projectComplex μ (complexVector (Entropy.Kosaki.realPart F)) +
      Complex.I • projectComplex μ (complexVector (imagPart F)) := by
  rw [← map_smul,← map_add,complexVector_parts]

variable (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hw : RealInsertion V ((magnetic μ).re T) w)
    (hv : RealInsertion V ((magnetic μ).im T) v)
include hμ hw hv

theorem complex_coordinates {F G : Lp ℝ 2 μ.toMeasure}
    (hF : F ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) (hb : bounded F)
    (hG : G ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) (hc : bounded G) :
    ⟪projectComplex μ (complexVector F),T (projectComplex μ (complexVector G))⟫_ℂ =
      pair timeMirror.sample (complexVector F) (complexVector w + Complex.I • complexVector v)
        (complexVector G) := by
  have hθ := timeMirror.preserving hμ
  rw [project_complexVector,project_complexVector,(magnetic μ).act,inner_add_right,
    inner_smul_right,(magnetic μ).pairing,(magnetic μ).pairing,hw F hF hb.abs G hG hc.abs,
    hv F hF hb.abs G hG hc.abs,pair_middle hθ _ _ _ hc.complex,real_pair hθ,real_pair hθ]

theorem complex_right {F : Lp ℝ 2 μ.toMeasure} {G : Lp ℂ 2 μ.toMeasure}
    (hF : F ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) (hb : bounded F)
    (hG : G ∈ lpMeas ℂ ℂ (localField V) 2 μ.toMeasure) (hc : bounded G) :
    ⟪projectComplex μ (complexVector F),T (projectComplex μ G)⟫_ℂ =
      pair timeMirror.sample (complexVector F) (complexVector w + Complex.I • complexVector v) G := by
  rw [project_parts G,map_add,map_smul,inner_add_right,inner_smul_right,
    complex_coordinates hμ hw hv hF hb (realPart_mem hG) hc.real,
    complex_coordinates hμ hw hv hF hb (imagPart_mem hG) hc.imag,
    pair_right (timeMirror.preserving hμ) _ _ hc]

theorem complex_of_real :
    Insertion V T (complexVector w + Complex.I • complexVector v) := by
  intro F hF hb G hG hc
  rw [project_parts F,inner_add_left,inner_smul_left,
    complex_right hμ hw hv (realPart_mem hF) hb.real hG hc,
    complex_right hμ hw hv (imagPart_mem hF) hb.imag hG hc,
    pair_left (timeMirror.preserving hμ) F _ hc]

end UniqueCFT.StripWindow.Interior.Bilateral
end
