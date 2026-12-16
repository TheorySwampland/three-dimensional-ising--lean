module

public import UniqueCFT.Lattice.Curve.Inversion
public import UniqueCFT.Lattice.Planar.Mixed.Net

/-! The finite-variation seam inside a punctured inverted window.
A Lipschitz extension is only used on the covering curve, so its
extra connecting arcs need not avoid the pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Narrow Entropy.Planar Bornology

variable {U W V G : Set ℂ} {c : ℂ}

theorem punctured_curve (h : CurveCover U) (hz : c ∉ closure G) :
    CurveCover (punctured c (U ∩ G)) := by
  obtain ⟨_,hl⟩ := lipschitz_closure (translated_avoids hz)
  obtain ⟨f,hf,he⟩ := hl.extend_finite_dimension
  obtain ⟨γ,u,v,hu,hγ,hc⟩ := h
  have hi : Isometry (fun z : ℂ => z - c) := Isometry.of_dist_eq fun _ _ => dist_sub_right _ _ _
  refine ⟨f ∘ ((fun z : ℂ => z - c) ∘ γ),u,v,hu,
    hf.comp_boundedVariationOn (hi.lipschitzWith.comp_boundedVariationOn hγ),?_⟩
  rintro z ⟨_,hz',hg⟩
  obtain ⟨s,hs,hs'⟩ := hc hz'
  have hm : inv z ∈ closure ((fun y => c+y) ⁻¹' G) := subset_closure hg
  refine ⟨s,hs,?_⟩
  simp only [Function.comp_apply,hs',add_sub_cancel_left]
  exact (he hm).symm.trans (inv_inv z)

theorem punctured_seam (h : PlanePartition U W V) (ho : IsOpen G)
    (_hb : IsBounded G) (_hc : CurveCover (frontier G)) (hz : c ∉ closure G) :
    ∃ Γ : Set ℂ, CurveCover Γ ∧ ∀ z ∈ closure (punctured c (U ∩ G)),
      z ≠ 0 → c + inv z ∈ G → c + inv z ∉ closure V →
      z ∈ interior (punctured c (W ∩ G) ∪ punctured c (U ∩ G) ∪ Γ) := by
  refine ⟨_,punctured_curve h.seam hz,?_⟩
  intro z _ hn hg hv
  have hi := punctured_open c (ho.inter (show IsOpen (closure V)ᶜ from isClosed_closure.isOpen_compl))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hi.mem_nhds ⟨hn,hg,hv⟩] with w hw
  by_cases hu : c + inv w ∈ U
  · exact .inl (.inr ⟨hw.1,hu,hw.2.1⟩)
  by_cases hc : c + inv w ∈ W
  · exact .inl (.inl ⟨hw.1,hc,hw.2.1⟩)
  exact .inr ⟨hw.1,fun he => he.elim (fun h => h.elim hu hc)
    (fun h => hw.2.2 (subset_closure h)),hw.2.1⟩

end UniqueCFT.Geometry.Kelvin
end
