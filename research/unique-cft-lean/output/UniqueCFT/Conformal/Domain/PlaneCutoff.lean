module

public import UniqueCFT.Conformal.Domain.PlaneGuard
public import UniqueCFT.Conformal.Spectrum.PlaneSwap
public import UniqueCFT.Geometry.Pulse.Develop

/-! Support of a physical time section in the sampling plane. The
two planar axes are interchanged in the null frame. A vanishing
section gives the zero bounded multiplier at every truncation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Entropy.Planar GNS.Spectrum
open UniqueCFT.Geometry

attribute [local instance] Wick.plane_le

theorem section_support (f : RealTest) (s : ℝ) {x : Place}
    (hx : x ∈ tsupport (sectionAt s f)) : join s x ∈ tsupport (⇑f) := by
  change x ∈ join s ⁻¹' tsupport (⇑f)
  refine closure_minimal ?_ ((isClosed_tsupport (⇑f)).preimage (smooth_join s).continuous) hx
  intro y hy
  exact subset_tsupport (⇑f) (show join s y ∈ Function.support (⇑f) from hy)

theorem time_nullFrame (x : Point 2) : Pulse.time (nullFrame x) = x 0 := by
  simp [nullFrame,Wedge.ofSpaceTime,Pulse.time]

theorem planar_nullFrame (s : ℝ) (x : Place) :
    Wick.planeSwap (Pulse.position (nullFrame (join s x))) = planar x := by
  change (⟨((join s x 1 - join s x 0) + (join s x 1 + join s x 0)) / 2,
    join s x 2⟩ : ℂ) = planar x
  have hx : join s x 1 = x 0 := join_succ s x 0
  have hy : join s x 2 = x 1 := join_succ s x 1
  apply Complex.ext <;> simp [planar,hx,hy]

variable {μ : FieldLaw} {f : RealTest} {s : ℝ}

theorem reading_zero_of_no_section (F : Reading globalGerm μ.toMeasure)
    (h : ∀ z ∈ tsupport (⇑f), z 0 ≠ s) : F.value f s = 0 := by
  have he := F.same f 0 s s fun z hz => by
    change f z = 0
    exact image_eq_zero_of_notMem_tsupport fun hz' => h z hz' hz
  simpa only [map_zero,Pi.zero_apply] using he

theorem cutoff_op_zero (F : Reading globalGerm μ.toMeasure)
    (h : F.value f s = 0) (n : ℕ) : (record (F.measurable f s) n).op = 0 := by
  apply operator_ext
  intro x
  refine ((record (F.measurable f s) n).op_ae x).trans ?_
  rw [h]
  refine Filter.Eventually.of_forall fun ω => ?_
  change (truncate n ((0 : Lp ℝ 2 μ.toMeasure) ω) : ℂ) * x.val ω =
    (0 : Lp ℂ 2 μ.toMeasure) ω
  simp [truncate]

namespace Profile.Regular

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {P : Profile}
    (D : Regular P hμ)

theorem measurable_of_section (hf : HasCompactSupport (⇑f))
    {K : Set ℂ} (hk : ∀ x ∈ tsupport (sectionAt s f), planar x ∈ K) :
    AEStronglyMeasurable[localGerm K] (D.reading.value f s) μ.toMeasure := by
  let u : trials := ⟨sectionAt s f,section_mem hf s⟩
  have hr : region u ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk x hx
  rw [D.reading_value hf]
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp (D.limit_local u)).mono (localGerm_mono hr)

theorem cutoff_mem_readings (hf : HasCompactSupport (⇑f))
    {K : Set ℂ} (hk : ∀ x ∈ tsupport (sectionAt s f), planar x ∈ K) (n : ℕ) :
    (record (D.reading.measurable f s) n).op ∈ readings globalGerm (localGerm K) μ.toMeasure :=
  ⟨_,record (D.reading.measurable f s) n,(record (D.measurable_of_section hf hk) n).measurable,rfl⟩

end Profile.Regular
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
