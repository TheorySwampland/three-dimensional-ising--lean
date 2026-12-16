module

public import UniqueCFT.Entropy.Planar.System

/-! A measure-preserving change of plane coordinates induces one
vacuum-preserving unitary and transports every local multiplier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Geometry.Wedge Set

variable {α : Type*} {m n v : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {φ : α ≃ᵐ α}

variable (m μ) in
structure Transport (φ : α ≃ᵐ α) : Prop where
  preserving : MeasurePreserving φ μ μ
  forward : Measurable[m, m] φ
  backward : Measurable[m, m] φ.symm

namespace Transport

variable (h : Transport m μ φ)
include h

theorem symm : Transport m μ φ.symm :=
  ⟨h.preserving.symm _, h.backward, h.forward⟩

theorem adapted {E : Type*} [TopologicalSpace E] {f : α → E}
    (hn : Measurable[v, n] φ) (hf : AEStronglyMeasurable[n] f μ) :
    AEStronglyMeasurable[v] (f ∘ φ) μ :=
  ⟨_, hf.stronglyMeasurable_mk.comp_measurable hn,
    h.preserving.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk⟩

theorem bound {f : α → ℝ} (hn : Measurable[v, n] φ) (hf : RecordBound μ n f) :
    RecordBound μ v (f ∘ φ) := by
  obtain ⟨K, hk⟩ := hf.bound
  exact ⟨h.adapted hn hf.measurable, K, h.preserving.quasiMeasurePreserving.ae hk⟩

def pull : Space m μ →ₗᵢ[ℂ] Space m μ where
  toFun x := ⟨Lp.compMeasurePreserving φ h.preserving x.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((h.adapted h.forward (lpMeas.aestronglyMeasurable x)).congr
        (Lp.coeFn_compMeasurePreserving x.val h.preserving).symm)⟩
  map_add' x y := Subtype.ext (map_add (Lp.compMeasurePreservingₗᵢ ℂ φ h.preserving) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (Lp.compMeasurePreservingₗᵢ ℂ φ h.preserving) z x.val)
  norm_map' x := Lp.norm_compMeasurePreserving x.val h.preserving

theorem pull_ae (x : Space m μ) :
    (h.pull x).val =ᵐ[μ] x.val ∘ φ :=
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
    h.motion.conjStarAlgEquiv hf.op = (h.bound h.forward hf).op := by
  apply operator_ext
  intro x
  obtain ⟨y, rfl⟩ := h.motion.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h.motion.symm_apply_apply]
  refine ((h.motion_ae _).trans (h.preserving.quasiMeasurePreserving.ae_eq_comp
    (hf.op_ae y))).trans ?_
  filter_upwards [h.motion_ae y, (h.bound h.forward hf).op_ae (h.motion y)] with ω he hx
  rw [hx, he]
  rfl

theorem reading (hn : Measurable[v, n] φ)
    {T : Op (Space m μ)} (ht : T ∈ readings m n μ) :
    h.motion.conjStarAlgEquiv T ∈ readings m v μ := by
  obtain ⟨f, hf, hm, rfl⟩ := ht
  exact ⟨_, h.bound h.forward hf, h.adapted hn hm, h.multiplier hf⟩

end Transport
end UniqueCFT.Entropy.Planar
end
