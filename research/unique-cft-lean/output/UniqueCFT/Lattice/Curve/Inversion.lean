module

public import UniqueCFT.Lattice.Planar.PatchKelvin
public import UniqueCFT.Entropy.Curve.Lower

/-! Pullback of planar windows by a one-pole inversion. The point at
infinity is omitted from every window, including the exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Narrow Entropy.Planar Set Bornology

def punctured (c : ℂ) (U : Set ℂ) := {z : ℂ | z ≠ 0 ∧ c + inv z ∈ U}

variable {A B U V : Set ℂ} {c : ℂ}

theorem punctured_eq (hu : c ∉ U) :
    punctured c U = (fun z => c + inv z) ⁻¹' U := by
  ext z
  exact ⟨fun h => h.2,fun h => ⟨fun e => hu (by simpa [e] using h),h⟩⟩

theorem punctured_open (c : ℂ) (hu : IsOpen U) : IsOpen (punctured c U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hu'⟩
  have h := (continuousAt_const (y := c)).add (continuousAt_inv hz)
  exact Filter.inter_mem (isClosed_singleton.isOpen_compl.mem_nhds
    (show z ∈ ({0} : Set ℂ)ᶜ from hz)) (h.preimage_mem_nhds (hu.mem_nhds hu'))

theorem punctured_union (c : ℂ) (A B : Set ℂ) :
    punctured c (A ∪ B) = punctured c A ∪ punctured c B := by
  ext z
  exact and_or_left

theorem punctured_mono (c : ℂ) (hi : U ⊆ V) : punctured c U ⊆ punctured c V :=
  fun _ h => ⟨h.1,hi h.2⟩

theorem punctured_disjoint (c : ℂ) (hd : Disjoint U V) :
    Disjoint (punctured c U) (punctured c V) :=
  disjoint_left.mpr fun _ hu hv => disjoint_left.mp hd hu.2 hv.2

theorem translated_avoids (hu : c ∉ closure U) :
    0 ∉ closure ((fun z => c + z) ⁻¹' U) := by
  intro hh
  have hi := (continuous_const.add continuous_id).closure_preimage_subset U hh
  exact hu (by simpa using hi)

theorem translated_cover (c : ℂ) (hu : CurveCover (frontier U)) :
    CurveCover (frontier ((fun z => c + z) ⁻¹' U)) := by
  have hi : Isometry (Homeomorph.addLeft c).symm :=
    Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  exact Patch.cover_preimage (f := Homeomorph.addLeft c) hi.lipschitzWith hu

theorem punctured_bounded (hu : c ∉ closure U) : IsBounded (punctured c U) := by
  rw [punctured_eq (fun h => hu (subset_closure h))]
  exact bounded_preimage (translated_avoids hu)

theorem punctured_cover (ho : IsOpen U) (hb : IsBounded U) (hu : c ∉ closure U)
    (hc : CurveCover (frontier U)) : CurveCover (frontier (punctured c U)) := by
  rw [punctured_eq (fun h => hu (subset_closure h))]
  have hi : Isometry (fun z : ℂ => c + z) := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  exact (translated_cover c hc).kelvin (ho.preimage hi.continuous)
    (hi.antilipschitzWith.isBounded_preimage hb) (translated_avoids hu)

theorem punctured_windows (h : Entropy.Sweep.Curve.Windows U A B)
    (hc : c ∉ closure (U ∪ A ∪ B)) :
    Entropy.Sweep.Curve.Windows (punctured c U) (punctured c A) (punctured c B) := by
  have ht (E : Set ℂ) (hi : E ⊆ U ∪ A ∪ B) : IsBounded (punctured c E) :=
    punctured_bounded (fun he => hc (closure_mono hi he))
  exact ⟨punctured_open c h.base,punctured_open c h.left,punctured_open c h.right,
    ht _ (subset_union_left.trans subset_union_left),ht _ (subset_union_right.trans subset_union_left),
    ht _ subset_union_right,punctured_disjoint c h.base_left,punctured_disjoint c h.base_right,
    punctured_disjoint c h.gap⟩

end UniqueCFT.Geometry.Kelvin
end
