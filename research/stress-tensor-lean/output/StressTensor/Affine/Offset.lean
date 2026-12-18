module

public import StressTensor.Affine.Grid
public import UniqueCFT.Lattice.Report.Speed.Residue
public import UniqueCFT.Lattice.Report.ReverseBackShift
public import UniqueCFT.Lattice.Report.Response.Block.Mean
import Mathlib.Tactic.Abel

/-! Offset averaging. At every positive integer scale the finite set
of sites is counted exactly once as a center. Re-anchoring an occupied
center is a permutation of the labels of that same finite experiment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open QFTModel.Ising3D
open scoped BigOperators
open UniqueCFT.Report.Response.Block (owner owner_eq owner_shift Index siteIndex cell_card)

variable {D : Finset Site} {s : ℕ} {o : Site}

theorem owner_zero (hs : 0 < s) : owner s 0 = 0 :=
  owner_eq hs (by
    rw [UniqueCFT.Report.Seam.mem_cell]
    simp only [smul_zero, sub_zero, Pi.zero_apply, mul_zero]
    exact fun _ => by omega)

theorem mem_centers (hs : 0 < s) (ho : o ∈ D) {j : Site} :
    j ∈ centers D s o ↔ ∃ i ∈ D, owner s (i-o) = j := by
  simp only [centers, Finset.mem_insert, Finset.mem_image, or_iff_right_iff_imp]
  intro h
  subst j
  exact ⟨o, ho, by rw [sub_self, owner_zero hs]⟩

theorem owner_sub (hs : 0 < s) (x o j : Site) :
    owner s (x - (o + s • j)) = owner s (x-o) - j := by
  rw [show x - (o + s • j) = x - o + s • (-j) by rw [smul_neg]; abel, owner_shift hs,
    sub_eq_add_neg (owner s _)]

def reanchor (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (hj : center D s o j ∈ D) : Label D s o ≃ Label D s (center D s o j) :=
  Equiv.subtypeEquiv (Equiv.subRight j.val) (by
    intro k
    rw [mem_centers hs ho, mem_centers hs hj]
    have he : (Equiv.subRight j.val) k = k - j.val := rfl
    simp only [center, owner_sub hs, he, sub_left_inj])

theorem reanchor_label (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (hj : center D s o j ∈ D) (x : ↥D) :
    reanchor hs ho j hj (label D s o x) = label D s (center D s o j) x :=
  Subtype.ext (owner_sub hs x.val o j.val).symm

theorem reanchor_origin (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (hj : center D s o j ∈ D) :
    reanchor hs ho j hj j = origin D s (center D s o j) :=
  Subtype.ext (sub_self j.val)

theorem reanchor_center (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (hj : center D s o j ∈ D) (k : Label D s o) :
    center D s (center D s o j) (reanchor hs ho j hj k) = center D s o k := by
  change o + s • j.val + s • (k.val - j.val) = o + s • k.val
  rw [smul_sub]
  abel

abbrev Offset := Index
abbrev Row (D : Finset Site) (s : ℕ) := Σ o : Offset s, Label D s o.val

def rowSite (D : Finset Site) (s : ℕ) (p : Row D s) := center D s p.1.val p.2

theorem rowSite_injective (D : Finset Site) (hs : 0 < s) :
    Function.Injective (rowSite D s) := by
  rintro ⟨o,j⟩ ⟨p,k⟩ h
  have he : (j.val, o) = (k.val, p) := (siteIndex hs).symm.injective h
  obtain rfl := congrArg Prod.snd he
  exact congrArg (Sigma.mk o) (Subtype.ext (congrArg Prod.fst he))

theorem rowSite_cover (hs : 0 < s) (hx : o ∈ D) :
    o ∈ Finset.univ.image (rowSite D s) := by
  obtain ⟨⟨j,k⟩, e⟩ := (siteIndex hs).symm.surjective o
  change k.val + s • j = o at e
  have hj : owner s (o - k.val) = j := by
    rw [← e, add_sub_cancel_left, ← zero_add (s • j), owner_shift hs, owner_zero hs, zero_add]
  have hl : j ∈ centers D s k.val :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨o, hx, hj⟩)
  exact Finset.mem_image.mpr ⟨⟨k, ⟨j,hl⟩⟩, Finset.mem_univ _, e⟩

/-- A fine window T may be strictly smaller than the observed box. -/
theorem sum_by_offset (hs : 0 < s) {T : Finset Site} (hT : T ⊆ D) (F : Site → ℝ) :
    (∑ o : Offset s, ∑ j : Label D s o.val,
      if center D s o.val j ∈ T then F (center D s o.val j) else 0) = ∑ i ∈ T, F i := by
  have hh : (Finset.univ.image (rowSite D s)).filter (fun i => i ∈ T) = T := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨rowSite_cover hs (hT hi), hi⟩⟩
  have he := Finset.sum_image (f := fun i => if i ∈ T then F i else 0)
    (g := rowSite D s) (s := Finset.univ) (rowSite_injective D hs).injOn
  rw [← Finset.sum_filter, hh] at he
  rw [he, Fintype.sum_sigma]
  rfl

/-- Each original site occurs with probability 1/s³ under a uniform
choice of the grid offset. -/
theorem average_by_offset (hs : 0 < s) {T : Finset Site} (hT : T ⊆ D) (F : Site → ℝ) :
    (𝔼 o : Offset s, ∑ j : Label D s o.val,
      if center D s o.val j ∈ T then F (center D s o.val j) else 0) =
        (s : ℝ)^(-3 : ℝ) * ∑ i ∈ T, F i := by
  have hcard : Fintype.card (Offset s) = s^3 :=
    (Fintype.card_coe _).trans (cell_card s)
  rw [Fintype.expect_eq_sum_div_card, sum_by_offset hs hT, hcard, Nat.cast_pow,
    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_eq_inv_mul]

end StressTensor.Affine
end
