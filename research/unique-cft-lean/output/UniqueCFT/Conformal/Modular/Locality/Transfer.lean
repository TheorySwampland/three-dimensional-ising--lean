module

public import UniqueCFT.Conformal.Modular.Locality.Translation
public import UniqueCFT.Conformal.Modular.Locality.Reading
public import UniqueCFT.Conformal.Magnetic.HeatTranslation

/-! Horizontal continuation of reflected future correlations.
Projection onto the magnetic plane intertwines the horizontal shift.
The positive Euclidean time displacement becomes the full width of
the holomorphic strip in the remaining real displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Coupling Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Place join)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {d : ℝ} {x y : Lp ℂ 2 μ.toMeasure}

theorem slide_future (z : Place) (hy : y ∈ future μ) :
    slide hμ z y ∈ future μ := by
  have hm : Measurable[localField positiveTime,localField positiveTime]
      (Coupling.shift (join 0 z)) := by
    refine (measurable_shift_local _ _).mono (localField_mono ?_) le_rfl
    rintro _ ⟨u,hu,rfl⟩
    change 0 < u 0 + join 0 z 0
    simpa using (show 0 < u 0 from hu)
  obtain ⟨f,hf,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hy
  have hp := shift_preserving hμ (join 0 z)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_, hf.comp_measurable hm, (Lp.coeFn_compMeasurePreserving y hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp he)⟩

theorem horizontal_pairing (hd : 0 ≤ d) (hx : x ∈ future μ) (hy : y ∈ future μ)
    (z : Place) :
    ⟪(identification hμ hR).symm ((plane μ).orthogonalProjectionOnto x),
      (timeHeat R).T d (translation R (join 0 z)
        ((identification hμ hR).symm ((plane μ).orthogonalProjectionOnto y)))⟫_ℂ =
      ∫ ω, conj (x (timeMirror.sample ω)) * y (Coupling.shift (join 0 z) (tick d ω))
        ∂μ.toMeasure := by
  let D := actualPlane hμ (actualPair hR) (partner_spec hR)
  let J := identification hμ hR
  let P := (plane μ).orthogonalProjectionOnto
  let w := translation R (join 0 z) (J.symm (P y))
  have he : P (slide hμ z y) = J w := by
    apply Subtype.ext
    unfold w J P
    rw [identification_spatial, LinearIsometryEquiv.apply_symm_apply, slide_project]
    rfl
  have hz := slide_future hμ z hy
  have hr := project_shift hμ hR hd hz he
  have hv : sampleShift hμ d (slide hμ z y) =ᵐ[μ.toMeasure]
      fun ω => y (Coupling.shift (join 0 z) (tick d ω)) :=
    (sample_ae hμ d _).trans ((tick_preserving hμ d).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving y (shift_preserving hμ (join 0 z))))
  change ⟪J.symm (P x), (timeHeat R).T d w⟫_ℂ = _
  rw [← J.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  change ⟪P x, identification hμ hR ((timeHeat R).T d w)⟫_ℂ = _
  rw [← hr]
  exact (D.separation.reflected_integral D.preserve D.fixed D.reverse hx
    (sampleShift_future hμ hd hz) Filter.EventuallyEq.rfl hv).symm

include hμ hR in
theorem horizontal_extension (hd : 0 < d) (hx : x ∈ future μ) (hy : y ∈ future μ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < d} ∧
      ∀ s : ℝ, F s = ∫ ω, conj (x (timeMirror.sample ω)) *
        y (Coupling.shift ((-s) • Diamond.space 0) (tick d ω)) ∂μ.toMeasure := by
  let J := identification hμ hR
  let P := (plane μ).orthogonalProjectionOnto
  obtain ⟨F,hF,he⟩ := heated_translation R (-Diamond.space 0)
    (by rw [← sub_eq_add_neg]; exact time_sub_space_future 0)
    (by rw [sub_neg_eq_add]; exact time_add_space_future 0)
    hd (J.symm (P x)) (J.symm (P y))
  refine ⟨F, hF, fun s => ?_⟩
  let z : Place := ![-s, 0]
  have hz : (-s) • Diamond.space 0 = join 0 z := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Diamond.Domain.Magnetic.Plane.join_succ]
      fin_cases j <;> simp [Diamond.space,z]
  rw [he, smul_neg, ← neg_smul, hz]
  exact horizontal_pairing hμ hR hd.le hx hy z

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
