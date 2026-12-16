module

public import UniqueCFT.Entropy.Planar.Adapted
public import UniqueCFT.Entropy.Planar.System

/-! A measure-preserving coordinate change respecting each record
modulo null events acts unitarily on its L² space. Versions of the
field transformation need only agree on the occupied configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Geometry.Wedge

variable {α : Type*} {m n v : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {φ : α ≃ᵐ α}

variable (m μ) in
structure AETransport (φ : α ≃ᵐ α) : Prop where
  preserving : MeasurePreserving φ μ μ
  forward : Adapted μ m m φ
  backward : Adapted μ m m φ.symm

theorem RecordBound.pull_ae {q : α → ℝ} (hq : RecordBound μ n q)
    (hp : MeasurePreserving φ μ μ) (hn : Adapted μ v n φ) :
    RecordBound μ v (q ∘ φ) := by
  obtain ⟨C,hC⟩ := hq.bound
  exact ⟨hn.pull hp hq.measurable,C,hp.quasiMeasurePreserving.ae hC⟩

namespace AETransport

variable (h : AETransport m μ φ)
include h

theorem symm : AETransport m μ φ.symm :=
  ⟨h.preserving.symm _, h.backward, h.forward⟩

def pull : Space m μ →ₗᵢ[ℂ] Space m μ where
  toFun x := ⟨Lp.compMeasurePreserving φ h.preserving x.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((h.forward.pull h.preserving (lpMeas.aestronglyMeasurable x)).congr
        (Lp.coeFn_compMeasurePreserving x.val h.preserving).symm)⟩
  map_add' x y := Subtype.ext (map_add (Lp.compMeasurePreservingₗᵢ ℂ φ h.preserving) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (Lp.compMeasurePreservingₗᵢ ℂ φ h.preserving) z x.val)
  norm_map' x := Lp.norm_compMeasurePreserving x.val h.preserving

theorem pull_ae (x : Space m μ) : (h.pull x).val =ᵐ[μ] x.val ∘ φ :=
  Lp.coeFn_compMeasurePreserving x.val h.preserving

theorem left_inverse (x : Space m μ) : h.symm.pull (h.pull x) = x := by
  apply eq_of_ae
  refine ((h.symm.pull_ae _).trans
    (h.symm.preserving.quasiMeasurePreserving.ae_eq_comp (h.pull_ae x))).trans ?_
  simp [Function.comp_def]

def motion : Motion (Space m μ) where
  toLinearEquiv := {
    toLinearMap := h.pull.toLinearMap
    invFun := h.symm.pull
    left_inv := h.left_inverse
    right_inv := h.symm.left_inverse }
  norm_map' := h.pull.norm_map

theorem motion_ae (x : Space m μ) :
    (h.motion x).val =ᵐ[μ] x.val ∘ φ := h.pull_ae x

theorem motion_symm : h.symm.motion = h.motion.symm := rfl

theorem vacuum_fixed [IsFiniteMeasure μ] : h.motion (vacuum m μ) = vacuum m μ := by
  apply eq_of_ae
  exact (h.motion_ae _).trans ((h.preserving.quasiMeasurePreserving.ae_eq_comp
    (vacuum_ae m μ)).trans (vacuum_ae m μ).symm)

variable [Fact (m ≤ m₀)]

theorem multiplier {f : α → ℝ} (hf : RecordBound μ m f) :
    h.motion.conjStarAlgEquiv hf.op = (hf.pull_ae h.preserving h.forward).op := by
  apply operator_ext
  intro x
  obtain ⟨y, rfl⟩ := h.motion.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h.motion.symm_apply_apply]
  refine ((h.motion_ae _).trans (h.preserving.quasiMeasurePreserving.ae_eq_comp
    (hf.op_ae y))).trans ?_
  filter_upwards [h.motion_ae y, (hf.pull_ae h.preserving h.forward).op_ae (h.motion y)]
    with ω he hx
  rw [hx, he]
  rfl

theorem reading (hn : Adapted μ v n φ) {T : Op (Space m μ)} (ht : T ∈ readings m n μ) :
    h.motion.conjStarAlgEquiv T ∈ readings m v μ := by
  obtain ⟨f,hf,hm,rfl⟩ := ht
  exact ⟨_,hf.pull_ae h.preserving h.forward,hn.pull h.preserving hm,h.multiplier hf⟩

end AETransport
end UniqueCFT.Entropy.Planar
end
