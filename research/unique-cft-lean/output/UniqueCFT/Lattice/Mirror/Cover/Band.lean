module

public import UniqueCFT.Lattice.Mirror.Cover.Tile

/-! A strip of height h on the boundary of a cube of radius r can be
covered by O(r/h) patches of radius ⌊h/M⌋, including singleton patches
when h is smaller than M. The implied constant is explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

variable {M r h : ℕ}

/-- Count intervals before replacing the integer radius by its scale. -/
theorem cell_count (hM : 0 < M) (L h : ℕ) :
    (2 * L / (h / M + 1) + 1) * h ≤ 2 * L * M + h := by
  have hs : h ≤ (h / M + 1) * M := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ h hM).le
  rw [add_mul, one_mul]
  refine Nat.add_le_add_right ((Nat.mul_le_mul_left _ hs).trans ?_) _
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- Uniform cost of a strip, after multiplication by its height. -/
def bandConstant (M : ℕ) : ℕ := 3 * (3 * (3 * (2 * ((4 * M + 1) * (2 * M + 1)))))

theorem bandConstant_pos (M : ℕ) : 0 < bandConstant M := by unfold bandConstant; positivity

theorem tile_count (hM : 0 < M) (hh : 0 < h) (hr : h ≤ r) :
    Fintype.card (Tile r h (h / M)) * h ≤ bandConstant M * r := by
  have ha : 2 * (2 * h) / (h / M + 1) + 1 ≤ 4 * M + 1 := by
    apply Nat.le_of_mul_le_mul_right _ hh
    refine (cell_count hM (2 * h) h).trans_eq ?_
    ring
  have hb : (2 * r / (h / M + 1) + 1) * h ≤ (2 * M + 1) * r := by
    refine (cell_count hM r h).trans ((Nat.add_le_add_left hr _).trans_eq ?_)
    ring
  simp only [Tile, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, bandConstant,
    mul_assoc]
  exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hb))))

/-- Every chosen center belongs to the original strip. No excess support
in directions normal to a face is introduced by the choice of centers. -/
theorem exists_band_cover (hM : 0 < M) (hh : 0 < h) (hr : h ≤ r) (i : Fin 3) :
    ∃ P : Finset (Site × ℕ),
      (∀ x : Site, Band r h i x → ∃ p ∈ P, latticeRadius (x - p.1) ≤ p.2) ∧
      (∀ p ∈ P, Band r h i p.1 ∧ p.2 = h / M) ∧
      P.card * h ≤ bandConstant M * r := by
  classical
  let valid (p : Tile r h (h / M)) := ∃ x : Site, Band r h i x ∧ p.Contains x
  let W := {p : Tile r h (h / M) // valid p}
  let center (p : W) : Site := Classical.choose p.property
  have hc (p : W) : Band r h i (center p) ∧ p.val.Contains (center p) :=
    Classical.choose_spec p.property
  let point (p : W) : Site × ℕ := (center p, h / M)
  refine ⟨Finset.univ.image point, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht⟩ := hx.exists_tile (h / M)
    let w : W := ⟨t, x, hx, ht⟩
    exact ⟨point w, Finset.mem_image_of_mem point (Finset.mem_univ w), Tile.diameter (p := t) ht (hc w).2⟩
  · intro p hp
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hc w).1, rfl⟩
  · refine (Nat.mul_le_mul_right h ?_).trans (tile_count hM hh hr)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    exact Fintype.card_subtype_le valid

end UniqueCFT.Mirror.Cover
end
