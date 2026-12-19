module

public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! The complex magnetic sphere on the same sample law. Its real and
imaginary parts belong to the actual real sphere, with no change of
probability space or of either local sigma field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling UniqueCFT.Entropy.Kosaki
open QFTModel.Ising3D
open scoped InnerProductSpace

abbrev Bulk (μ : FieldLaw) := Lp ℂ 2 μ.toMeasure

def complexSphere (μ : FieldLaw) : Submodule ℂ (Bulk μ) :=
  lpMeas ℂ ℂ (localField (inside 1)) 2 μ.toMeasure ⊓
    lpMeas ℂ ℂ (localField (outside 1)) 2 μ.toMeasure

abbrev Sphere (μ : FieldLaw) := ↥(complexSphere μ)

theorem closed_complexSphere (μ : FieldLaw) :
    IsClosed (complexSphere μ : Set (Bulk μ)) :=
  (isClosed_aestronglyMeasurable (localField_le (inside 1))).inter
    (isClosed_aestronglyMeasurable (localField_le (outside 1)))

instance complete_sphere (μ : FieldLaw) : CompleteSpace (Sphere μ) :=
  (closed_complexSphere μ).completeSpace_coe

variable {μ : FieldLaw}

theorem complexVector_mem_sphere {x : Ambient μ} (hx : x ∈ sphere μ) :
    complexVector x ∈ complexSphere μ :=
  ⟨complexVector_mem hx.1, complexVector_mem hx.2⟩

theorem mem_complexSphere_iff {x : Bulk μ} :
    x ∈ complexSphere μ ↔ realPart x ∈ sphere μ ∧ imagPart x ∈ sphere μ := by
  constructor
  · exact fun hx => ⟨⟨realPart_mem hx.1, realPart_mem hx.2⟩,
      ⟨imagPart_mem hx.1, imagPart_mem hx.2⟩⟩
  rintro ⟨hr, hi⟩
  rw [← complexVector_parts x]
  exact Submodule.add_mem _ (complexVector_mem_sphere hr)
    (Submodule.smul_mem _ _ (complexVector_mem_sphere hi))

def embed : Space μ →ₗᵢ[ℝ] Sphere μ where
  toFun x := ⟨complexVector x.val, complexVector_mem_sphere x.property⟩
  map_add' x y := Subtype.ext ((Complex.ofRealCLM.compLpL 2 μ.toMeasure).map_add x.val y.val)
  map_smul' r x := Subtype.ext ((Complex.ofRealCLM.compLpL 2 μ.toMeasure).map_smul r x.val)
  norm_map' x := by
    change ‖complexVector x.val‖ = ‖x.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      _ = (⟪complexVector x.val, complexVector x.val⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (complexVector x.val)).symm
      _ = _ := by rw [complexVector_inner, Complex.ofReal_re, real_inner_self_eq_norm_sq]

@[simp] theorem embed_val (x : Space μ) : (embed x).val = complexVector x.val := rfl

theorem embed_inner (x y : Space μ) : ⟪embed x, embed y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) :=
  complexVector_inner x.val y.val

def re : Sphere μ →L[ℝ] Space μ :=
  ((Complex.reCLM.compLpL 2 μ.toMeasure).comp
    ((complexSphere μ).subtypeL.restrictScalars ℝ)).codRestrict (sphere μ)
    (fun x => (mem_complexSphere_iff.mp x.property).1)

def im : Sphere μ →L[ℝ] Space μ :=
  ((Complex.imCLM.compLpL 2 μ.toMeasure).comp
    ((complexSphere μ).subtypeL.restrictScalars ℝ)).codRestrict (sphere μ)
    (fun x => (mem_complexSphere_iff.mp x.property).2)

@[simp] theorem re_val (x : Sphere μ) : (re x).val = realPart x.val := rfl
@[simp] theorem im_val (x : Sphere μ) : (im x).val = imagPart x.val := rfl

theorem parts (x : Sphere μ) : embed (re x) + Complex.I • embed (im x) = x :=
  Subtype.ext (complexVector_parts x.val)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
