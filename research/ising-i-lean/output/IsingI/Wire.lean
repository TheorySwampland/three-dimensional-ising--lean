module

public import IsingI.Marked.Leg
public import IsingI.WireBound.Field
import IsingI.Wire.Domain
import IsingI.Wire.Parity
import IsingI.WireBound.Monotone

/-! A folded hit is bounded by the limiting correlation of two auxiliary
spins. The comparison allows missing sites in both windows. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid RandomCurrent BoxHit

/-- Use the same wire strength for both reflected windows. Enlarging
the surviving symmetric double is allowed before taking the limit. -/
theorem foldHit_le_wire (n : ℕ) (i : Fin 3) {H : Finset ↥(box n)}
    (hh : H ⊆ (foldedBox n i).side) (o : Site) (r : ℕ)
    (hw : window n o r ⊆ (foldedBox n i).side)
    {T : Finset Site} (ht : ∀ z ∈ (foldedBox n i).both H H, z.val ∈ T)
    {C : ℝ} (hc : ∀ t : ℝ, 0 ≤ t → WireBound.wire t T o (reflectSite i o) r ≤ C) :
    foldHit (foldedBox n i) H (window n o r) ≤ C := by
  let M := foldedBox n i
  let S := (M.both H H).image Subtype.val
  have hbox : S ⊆ box n := Finset.image_subset_iff.mpr fun z _ => z.property
  have hst : S ⊆ T := Finset.image_subset_iff.mpr ht
  have he : inside (box n) S = (foldedBox n i).both H H := by
    ext z
    simp [S, M]
  have hlim := parity_le S o (reflectSite i o) r (C := C) fun t htt =>
    (WireBound.wire_mono hst _ _ _ t htt).trans (hc t htt)
  rw [← sector_grid hbox he hh hw 1, ← sector_grid hbox he hh hw 0] at hlim
  rw [foldHit_inter M H hw]
  apply (mul_le_mul_iff_left₀ (sector_pos M H (window n o r ∩ H))).mp
  exact (foldHit_mul_sector_le M hh Finset.inter_subset_right).trans
    (hlim.trans_eq (mul_comm _ _))

/-- The reflected comparison used both for intact and for damaged buffers. -/
theorem foldHit_le : FoldHitComparison WireBound.wire := by
  intro n i H W hh hw o r he T ht _ _ _ C hc
  subst W
  exact foldHit_le_wire n i hh o r hw ht hc

end IsingI.Wire
end
