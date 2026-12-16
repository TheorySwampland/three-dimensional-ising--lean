module

public import UniqueCFT.Entropy.Transfer.GermField
public import UniqueCFT.Field.Coupling.RigidLaw

/-!
# Transport of local magnetic germs

Uniform continuity of the inverse spatial map supplies a smaller
neighborhood at every requested width. For an unbounded planar set we
apply this argument separately to each bounded restriction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Metric Set Bornology QFTInfra.Foundation QFTModel.Ising3D

variable {F : Point 2 ≃ₜ Point 2} {g : ℂ ≃ₜ ℂ}
    {φ : TemperedField → TemperedField}

private theorem lift_symm (h : ∀ z, F (planeLift z) = planeLift (g z)) (z : ℂ) :
    F.symm (planeLift z) = planeLift (g.symm z) := by
  apply F.injective
  rw [Homeomorph.apply_symm_apply, h, Homeomorph.apply_symm_apply]

private theorem preimage_neighborhood (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z)) (U : Set ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ F ⁻¹' thickening d (planeLift '' U) ⊆
        thickening ε (planeLift '' (g ⁻¹' U)) := by
  obtain ⟨δ, hd, hd'⟩ := Metric.uniformContinuous_iff.mp hu ε he
  refine ⟨δ, hd, ?_⟩
  intro x hx
  obtain ⟨_, ⟨z, hz, rfl⟩, hx'⟩ := mem_thickening_iff.mp hx
  have hdist : dist (F.symm (F x)) (F.symm (planeLift z)) < ε := hd' hx'
  rw [Homeomorph.symm_apply_apply, lift_symm h] at hdist
  refine mem_thickening_iff.mpr ⟨_, ⟨g.symm z, ?_, rfl⟩, hdist⟩
  simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hz

theorem measurable_planeGerm_of_motion (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[localField (F ⁻¹' W), localField W] φ) (U : Set ℂ) :
    Measurable[planeGerm (g ⁻¹' U), planeGerm U] φ := by
  apply Measurable.of_comap_le
  apply le_iInf
  intro j
  obtain ⟨d, hd, hs⟩ := preimage_neighborhood hu h U (germWidth_pos j)
  exact (MeasurableSpace.comap_mono (planeGerm_le_localField U hd)).trans
    ((hm _).comap_le.trans (localField_mono hs))

private theorem bounded_preimage_ball (g : ℂ ≃ₜ ℂ) (U : Set ℂ) (r : ℝ) :
    IsBounded (g ⁻¹' (U ∩ closedBall 0 r)) := by
  refine ((isCompact_closedBall (0 : ℂ) r).image g.symm.continuous).isBounded.subset ?_
  exact fun z hz => ⟨g z, hz.2, g.symm_apply_apply z⟩

theorem measurable_localGerm_of_motion (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[localField (F ⁻¹' W), localField W] φ) (U : Set ℂ) :
    Measurable[localGerm (g ⁻¹' U), localGerm U] φ := by
  apply Measurable.of_comap_le
  rw [localGerm, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro j
  refine (measurable_planeGerm_of_motion hu h hm _).comap_le.trans ?_
  rw [← localGerm_eq (bounded_preimage_ball g U j)]
  exact localGerm_mono (preimage_mono inter_subset_left)

/-- Both directions are simultaneous in the choice of planar region. -/
theorem Rigid.germ (r : Rigid) (g : ℂ ≃ₜ ℂ)
    (h : ∀ z, r.motion (planeLift z) = planeLift (g z)) (U : Set ℂ) :
    Measurable[localGerm (g ⁻¹' U), localGerm U] r.sample ∧
    Measurable[localGerm U, localGerm (g ⁻¹' U)] r.sample.symm := by
  refine ⟨measurable_localGerm_of_motion r.motion_symm_uniform h r.sample_local U, ?_⟩
  have hm := measurable_localGerm_of_motion (F := r.motion.symm) (g := g.symm)
    r.motion_uniform (lift_symm h) r.sample_symm_local (g ⁻¹' U)
  rwa [show g.symm ⁻¹' (g ⁻¹' U) = U by ext; simp] at hm

end UniqueCFT.Coupling

end
