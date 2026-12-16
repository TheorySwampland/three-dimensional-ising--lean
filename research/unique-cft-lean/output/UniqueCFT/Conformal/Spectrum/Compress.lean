module

public import UniqueCFT.Conformal.Spectrum.Plane
public import UniqueCFT.Conformal.Spectrum.Transfer
import UniqueCFT.Field.Ordered.Total

/-! A sample translation followed by projection onto the plane depends
only on the original plane projection. Reflection after translation is
an involution, so the induced contraction is symmetric on future words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Entropy.Kosaki Entropy.Planar Filter
open Coupling (globalGerm localField localField_le)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

attribute [local instance] plane_le

abbrev future (μ : FieldLaw) := lpMeas ℂ ℂ (localField positiveTime) 2 μ.toMeasure
abbrev plane (μ : FieldLaw) := lpMeas ℂ ℂ globalGerm 2 μ.toMeasure

theorem sampleShift_future (ht : 0 ≤ t) {x : Lp ℂ 2 μ.toMeasure} (hx : x ∈ future μ) :
    sampleShift hμ t x ∈ future μ := by
  have hc : IsClosed (future μ : Set (Lp ℂ 2 μ.toMeasure)) :=
    isClosed_aestronglyMeasurable (localField_le _)
  refine (hc.preimage (sampleShift hμ t).continuous).closure_subset_iff.mpr ?_
    (OrderedTest.total hμ hx)
  intro y hy
  change sampleShift hμ t y ∈ future μ
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,u,rfl⟩ := hy
    rw [sampleShift_vector hμ ht]
    exact OrderedTest.vector_mem _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (D : Plane μ)

theorem Plane.sample_involutive (t : ℝ) :
    Function.Involutive (Coupling.shift (timeShiftVec 2 t) ∘ D.θ) := by
  intro ω
  ext f
  simp only [Function.comp_apply, Coupling.shift_apply, D.eval]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  simp only [reflectTest_apply, SchwartzMap.compSubConstCLM_apply]
  apply congrArg f
  ext i
  by_cases hi : i = 0 <;>
    simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection,hi,timeShiftVec]

def Plane.mirrorShift (t : ℝ) : Lp ℂ 2 μ.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 μ.toMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℂ D.θ D.preserve).comp (sampleShift hμ t)

theorem Plane.mirrorShift_twice (t : ℝ) (x : Lp ℂ 2 μ.toMeasure) :
    D.mirrorShift hμ t (D.mirrorShift hμ t x) = x := by
  let ρ := Coupling.shift (timeShiftVec 2 t) ∘ D.θ
  have hp := (Coupling.shift_preserving hμ (timeShiftVec 2 t)).comp D.preserve
  have he (y : Lp ℂ 2 μ.toMeasure) : D.mirrorShift hμ t y = Lp.compMeasurePreserving ρ hp y :=
    (Lp.compMeasurePreserving_comp_apply y _ _).symm
  rw [he, he]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x hp)).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (D.sample_involutive t ω)

theorem Plane.mirrorShift_pairing (ht : 0 ≤ t) {x y : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ future μ) (hy : y ∈ future μ) :
    ⟪D.mirrorShift hμ t x,y⟫_ℂ =
      ⟪(plane μ).orthogonalProjectionOnto (sampleShift hμ t x),
        (plane μ).orthogonalProjectionOnto y⟫_ℂ :=
  D.separation.reflected_complex D.preserve D.fixed D.reverse (sampleShift_future hμ ht hx) hy

include D in
theorem Plane.shift_symmetric (ht : 0 ≤ t) {x y : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ future μ) (hy : y ∈ future μ) :
    ⟪(plane μ).orthogonalProjectionOnto (sampleShift hμ t x),
      (plane μ).orthogonalProjectionOnto y⟫_ℂ =
      ⟪(plane μ).orthogonalProjectionOnto x,
        (plane μ).orthogonalProjectionOnto (sampleShift hμ t y)⟫_ℂ := by
  rw [← D.mirrorShift_pairing hμ ht hx hy]
  conv_rhs =>
    rw [← inner_conj_symm, ← D.mirrorShift_pairing hμ ht hy hx, inner_conj_symm,
      ← (D.mirrorShift hμ t).inner_map_map, D.mirrorShift_twice]

theorem project_self (x : Space globalGerm μ.toMeasure) :
    (plane μ).orthogonalProjectionOnto x.val = x :=
  Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)

include D in
theorem Plane.compress (ht : 0 ≤ t) {x : Lp ℂ 2 μ.toMeasure} (hx : x ∈ future μ) :
    (plane μ).orthogonalProjectionOnto
      (sampleShift hμ t ((plane μ).orthogonalProjectionOnto x).val) =
    (plane μ).orthogonalProjectionOnto (sampleShift hμ t x) := by
  have hb := complex_lpMeas_le (plane_below hμ)
  apply ext_inner_right ℂ
  intro z
  have he (y : Lp ℂ 2 μ.toMeasure) (hy : y ∈ future μ) :
      ⟪(plane μ).orthogonalProjectionOnto (sampleShift hμ t y),z⟫_ℂ =
        ⟪(plane μ).orthogonalProjectionOnto y,
          (plane μ).orthogonalProjectionOnto (sampleShift hμ t z.val)⟫_ℂ := by
    have ht' := D.shift_symmetric hμ ht hy (hb z.property)
    rwa [project_self] at ht'
  rw [he _ (hb ((plane μ).orthogonalProjectionOnto x).property), he _ hx, project_self]

end UniqueCFT.GNS.Spectrum.Wick
end
