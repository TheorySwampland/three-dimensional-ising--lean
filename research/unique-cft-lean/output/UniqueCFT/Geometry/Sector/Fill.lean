module

public import UniqueCFT.Geometry.Sector.Shadow
import Mathlib.Tactic.Linarith

/-!
# Filling the side of a punctured exterior

The side that remains after omitting one tip is exactly a flat
profile in its own frame. Raising that profile to the tip at the
origin recovers a subset of the region before the omission.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge Set

theorem exists_flat_cut {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) {z : ℝ} {Z : Finset ℝ}
    (hz : z ∉ Z) :
    ∃ h : Profile, Continuous h ∧ (∀ y, A ≤ h y ∧ h y ≤ B) ∧
      flatten z '' side A B Z z = region h ∧
      ∀ g : Profile, h ≤ g → g 0 = B →
        region g ⊆ flatten z '' punctured A B (insert z Z) := by
  obtain ⟨h,hc,hb,hl⟩ := exists_shadow ha hab hz
  have hs : flatten z '' side A B Z z = region h := by
    apply Subset.antisymm
    · apply interior_maximal _ (open_flatten z (isOpen_side ha _ _ _))
      rintro _ ⟨p,hp,rfl⟩
      have hp' : 0 < (flatten z p).1 := hp.2
      have hq := (hl _ hp').mpr ⟨hp.1.1.1, fun t ht =>
        (flatten_spacelike z _ _).mpr (hp.1.2 t ht)⟩
      exact ⟨hp', fun x => (hq x).le⟩
    · intro q hq
      obtain ⟨p,rfl⟩ := flatten_surjective z q
      have hp := pos_of_mem hq
      obtain ⟨hv,hs⟩ := (hl _ hp).mp (lt_cover hq)
      refine ⟨p, ⟨⟨?_, fun t ht => (flatten_spacelike z _ _).mp (hs t ht)⟩,hp⟩,rfl⟩
      exact (exterior_flatten_iff ha z p).mpr ⟨hv,
        add_pos_of_pos_of_nonneg (mul_pos hp (ha.trans hv)) (sq_nonneg _)⟩
  refine ⟨h,hc,hb,hs,?_⟩
  intro g hg h0 q hq
  obtain ⟨p,hp,rfl⟩ := (show q ∈ flatten z '' side A B Z z by
    rw [hs]
    exact region_anti hg hq)
  refine ⟨p, ⟨hp.1.1, ?_⟩, rfl⟩
  rw [Finset.forall_mem_insert]
  refine ⟨?_,hp.1.2⟩
  rw [← flatten_spacelike z, flatten_tip]
  have hh := lt_cover hq 0
  rw [h0,cover,sub_zero,← sub_lt_iff_lt_add',lt_div_iff₀ (pos_of_mem hq)] at hh
  simp only [spacelike, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, sub_zero]
  linarith only [hh]

end UniqueCFT.Geometry.Sector
end
