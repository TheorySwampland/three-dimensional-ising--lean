module

public import UniqueCFT.Conformal.Domain.TraceFrame
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Entropy.Planar.RigidGerm

/-! A tangential shift preserves the magnetic record and so does its
inverse. Their pullbacks on the entire law therefore commute with
projection onto that record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ)
open scoped InnerProductSpace

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem measurable_spatial (y : Place) :
    Measurable[globalGerm, globalGerm] (Coupling.shift (join 0 y)) := by
  let F := Homeomorph.subRight (join 0 y)
  let g := Homeomorph.subRight (Complex.mk (y 0) (y 1))
  have hu : UniformContinuous F.symm := uniformContinuous_id.add uniformContinuous_const
  have hl (z : ℂ) : F (planeLift z) = planeLift (g z) := by
    change planeLift z - join 0 y = planeLift (z - Complex.mk (y 0) (y 1))
    ext i
    cases i using Fin.cases with
    | zero => simp [planeLift]
    | succ j =>
      rw [Pi.sub_apply, join_succ]
      fin_cases j <;> simp [planeLift]
  have hm (W : Set (Point 2)) :
      Measurable[localField (F ⁻¹' W), localField W] (Coupling.shift (join 0 y)) := by
    have he : F ⁻¹' W = (fun x => x + join 0 y) '' W := by
      ext x
      exact ⟨fun hx => ⟨x - join 0 y, hx, sub_add_cancel _ _⟩, by
        rintro ⟨z,hz,rfl⟩
        change z + join 0 y - join 0 y ∈ W
        simpa using hz⟩
    rw [he]
    exact measurable_shift_local _ _
  have hl' := measurable_localGerm_of_motion hu hl hm univ
  rw [show g ⁻¹' univ = univ by ext; simp] at hl'
  exact hl'

def slide (y : Place) : Lp ℂ 2 μ.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 μ.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (Coupling.shift (join 0 y)) (shift_preserving hμ _)

theorem slide_plane (y : Place) {x : Lp ℂ 2 μ.toMeasure} (hx : x ∈ plane μ) :
    slide hμ y x ∈ plane μ := by
  have h := shift_preserving hμ (join 0 y)
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨hm.mk x ∘ Coupling.shift (join 0 y), hm.stronglyMeasurable_mk.comp_measurable
      (measurable_spatial y), ?_⟩
  exact (Lp.coeFn_compMeasurePreserving x h).trans
    (h.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk)

theorem slide_cancel (y : Place) (x : Lp ℂ 2 μ.toMeasure) :
    slide hμ (-y) (slide hμ y x) = x := by
  have he (ω : TemperedField) :
      Coupling.shift (join 0 y) (Coupling.shift (join 0 (-y)) ω) = ω := by
    have hn : join 0 (-y) = -(join 0 y) := by
      ext i
      cases i using Fin.cases <;> simp
    ext f
    rw [Coupling.shift_apply, Coupling.shift_apply, hn]
    apply congrArg ω
    apply SchwartzMap.ext
    intro w
    rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply]
    exact congrArg f (by abel)
  have hm := shift_preserving hμ (join 0 (-y))
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (slide hμ y x) hm).trans ?_
  refine (hm.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving x (shift_preserving hμ (join 0 y)))).trans ?_
  exact .of_forall fun ω => congrArg x (he ω)

theorem slide_project (y : Place) (x : Lp ℂ 2 μ.toMeasure) :
    ((plane μ).orthogonalProjectionOnto (slide hμ y x)).val =
      slide hμ y ((plane μ).orthogonalProjectionOnto x).val := by
  let P := (plane μ).orthogonalProjectionOnto
  let u : plane μ := ⟨_,slide_plane hμ y (P x).property⟩
  have he : P (slide hμ y x) = u := by
    apply ext_inner_right ℂ
    intro z
    let w : plane μ := ⟨_,slide_plane hμ (-y) z.property⟩
    have hp (v : Lp ℂ 2 μ.toMeasure) :
        ⟪slide hμ y v,z.val⟫_ℂ = ⟪v,w.val⟫_ℂ := by
      rw [← (slide hμ (-y)).inner_map_map,slide_cancel]
    change ⟪(plane μ).orthogonalProjectionOnto _,z⟫_ℂ = ⟪slide hμ y (P x).val,z.val⟫_ℂ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hp, hp]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w x).symm
  exact congrArg Subtype.val he

end UniqueCFT.GNS.Spectrum.Wick
end
