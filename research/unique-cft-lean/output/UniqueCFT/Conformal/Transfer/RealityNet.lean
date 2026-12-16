module

public import UniqueCFT.Conformal.Transfer.RealityPlane

/-! Ordinary complex conjugation preserves each local plane algebra.
Its generators are real multipliers and corrected conditioning onto a
record. This argument does not require a split representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy Kosaki Planar PulseWord.Algebra QFTModel.Ising3D
open Coupling (globalGerm localGerm localGerm_le_globalGerm)
open scoped ComplexConjugate

variable {μ : FieldLaw}

theorem planeConjugation_reading {f : TemperedField → ℝ}
    (h : RecordBound μ.toMeasure globalGerm f) : (planeConjugation μ).push h.op = h.op := by
  apply Planar.operator_ext
  intro x
  rw [Conjugation.push_apply]
  filter_upwards [planeConjugation_ae (h.op ((planeConjugation μ).act x)),
    h.op_ae ((planeConjugation μ).act x), planeConjugation_ae x, h.op_ae x]
    with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem planeConjugation_extends
    {T : Space globalGerm μ.toMeasure →L[ℂ] Space globalGerm μ.toMeasure}
    {a : Single.Plane μ →L[ℝ] Single.Plane μ} (h : (magnetic μ).Extends T a) :
    (planeConjugation μ).push T = T := by
  have he (x : Single.Plane μ) :
      (planeConjugation μ).push T ((magnetic μ).lift x) = T ((magnetic μ).lift x) := by
    rw [Conjugation.push_apply, planeConjugation_lift, h, planeConjugation_lift]
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x,y,rfl⟩ := (magnetic μ).total z
  rw [map_add, map_smul, he, he, ← map_smul, ← map_add]

theorem planeConjugation_projection (μ : FieldLaw) (U : Set ℂ) :
    (planeConjugation μ).push (projection μ.toMeasure (localGerm_le_globalGerm U)) =
      projection μ.toMeasure (localGerm_le_globalGerm U) :=
  planeConjugation_extends (a := (Single.region μ U).starProjection) (Single.projection_complex U)

theorem planeConjugation_update (D : Records μ) (u : Planar.Patch) :
    (planeConjugation μ).push (D.update u) = D.update u := by
  unfold Records.update Correction.op
  rw [Conjugation.push_mul, Conjugation.push_mul, planeConjugation_reading,
    planeConjugation_projection]

theorem planeConjugation_net (D : Records μ) (U : Set ℂ) :
    (planeConjugation μ).image (D.net U) = D.net U := by
  have he : D.net U ≤ (planeConjugation μ).image (D.net U) := by
    apply D.system.net_le.mpr
    intro u hu
    apply (D.correction u).stage_le.mpr
    constructor
    · change (planeConjugation μ).push (D.update u) ∈ D.net U
      rw [planeConjugation_update]
      exact D.update_mem (i := u) hu
    · rintro _ ⟨f,hf,hm,rfl⟩
      rw [Conjugation.mem_image,planeConjugation_reading]
      exact D.system.reading_mem (i := u) hu ⟨f,hf,hm,rfl⟩
  exact le_antisymm (((planeConjugation μ).image_mono he).trans_eq
    ((planeConjugation μ).image_twice _)) he

theorem planeConjugation_mem (D : Records μ) {U : Set ℂ}
    {T : Space globalGerm μ.toMeasure →L[ℂ] Space globalGerm μ.toMeasure} (h : T ∈ D.net U) :
    (planeConjugation μ).push T ∈ D.net U := by
  rw [← Conjugation.mem_image,planeConjugation_net]
  exact h

end UniqueCFT.StripWindow.Interior
end
