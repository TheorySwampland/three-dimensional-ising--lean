module

public import UniqueCFT.Conformal.Modular.Locality.TranslateZero
public import UniqueCFT.Conformal.Modular.Locality.Record
public import UniqueCFT.Conformal.Modular.Locality.Half

/-! Positive-time heat images of bounded records in one arbitrary
open half-plane are total. A bounded planar window can be translated
into the half-plane along an entire ray. Analyticity continues the
vanishing matrix element back to the original window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Metric Coupling Entropy.Kosaki Submodule
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Place join)
open scoped InnerProductSpace

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (e : Circle) (β : ℝ) {h : ℝ}

def halfHeated (h : ℝ) : Set (space R) :=
  {x | ∃ y : space R, (identification hμ hR y).val ∈
        lpMeas ℂ ℂ (localGerm {z : ℂ | β < ((e : ℂ) * z).im}) 2 μ.toMeasure ∧
      (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, ‖(identification hμ hR y).val ω‖ ≤ C) ∧
      x = (timeHeat R).T h y}

theorem translate_mem_halfHeated (j : ℕ) {s : ℝ} (hs : β + j < s)
    {y : space R} (hy : (identification hμ hR y).val ∈
      lpMeas ℂ ℂ (localGerm (closedBall 0 j)) 2 μ.toMeasure)
    (hb : ∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, ‖(identification hμ hR y).val ω‖ ≤ C) :
    (timeHeat R).T h (translation R (s • direction e) y) ∈ halfHeated hμ hR e β h := by
  rw [direction_smul]
  let u := s • planeNormal e
  let x := (identification hμ hR y).val
  have hp := shift_preserving hμ (join 0 u)
  have he := Lp.coeFn_compMeasurePreserving x hp
  refine ⟨translation R (join 0 u) y, ?_, ?_, rfl⟩
  · rw [identification_spatial]
    apply complex_lpMeas_le (lpMeas_mono _ (localGerm_mono (translate_ball e β j s hs)))
    have hm := mem_lpMeas_iff_aestronglyMeasurable.mp hy
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨hm.mk x ∘ Coupling.shift (join 0 u),
        hm.stronglyMeasurable_mk.comp_measurable (measurable_spatial_local u _), ?_⟩
    exact he.trans (hp.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk)
  · rw [identification_spatial]
    obtain ⟨C, hC⟩ := hb
    refine ⟨C, ?_⟩
    filter_upwards [he, hp.quasiMeasurePreserving.ae hC] with ω h₁ h₂
    change ‖Lp.compMeasurePreserving _ hp x ω‖ ≤ C
    rw [h₁]
    exact h₂

theorem dense_halfHeated (hh : 0 < h) :
    Dense (Submodule.span ℂ (halfHeated hμ hR e β h) : Set (space R)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun ξ hξ => ?_
  rw [Submodule.mem_bot]
  refine timeHeat_total hh ?_
  let L := (innerSL ℂ ξ).comp ((axis R Diamond.time time_future).act (Diamond.Domain.vertical h))
  refine local_record_total hμ hR L ?_
  intro j y hy hb
  have he := direction_future e
  refine heated_zero_of_ray (direction e) he.1 he.2 hh (b := β + j) ?_
  intro s hs
  exact (Submodule.mem_orthogonal' _ _).mp hξ _
    (Submodule.le_topologicalClosure _ (Submodule.subset_span
      (translate_mem_halfHeated hμ hR e β j hs hy hb)))

end UniqueCFT.GNS.Spectrum.Wick
end
