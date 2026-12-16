module

public import UniqueCFT.Lattice.Record.Screen
import IsingI.Harnack.Cut

/-!
# Reflection-invariant lattice heights

The distance to a finite subset of the plane changes by at most one
on a nearest-neighbor bond. Its integer level sets therefore suffice
as separators, even at boundary sites of the finite cube.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack (radius_symm radius_triangle)

structure Height where
  value : Site → ℕ
  lipschitz : ∀ x y, value x ≤ value y + latticeRadius (x - y)
  reflected : ∀ x, value (reflectSite 0 x) = value x

instance : CoeFun Height (fun _ => Site → ℕ) := ⟨Height.value⟩

namespace Height

private theorem reflect_distance (x : Site) (u : PlaneSite) :
    latticeRadius (reflectSite 0 x - planeEmbed u) = latticeRadius (x - planeEmbed u) := by
  unfold latticeRadius
  apply Finset.sup_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i
    simp [reflectSite_apply, planeEmbed]
  · simp [reflectSite_apply, hi]

/-- The fallback height is used only for an empty observed set. -/
def distance (A : Finset PlaneSite) (fallback : ℕ) : Height where
  value x := if ha : A.Nonempty then A.inf' ha (fun u => latticeRadius (x - planeEmbed u))
    else fallback
  lipschitz x y := by
    split
    · rename_i ha
      obtain ⟨u, hu, he⟩ :=
        Finset.exists_mem_eq_inf' ha (fun i => latticeRadius (y - planeEmbed i))
      rw [he]
      exact (Finset.inf'_le _ hu).trans (by
        rw [add_comm]
        exact radius_triangle x y (planeEmbed u))
    · exact Nat.le_add_right _ _
  reflected x := by simp only [reflect_distance]

variable {A : Finset PlaneSite} {r : ℕ}

theorem distance_zero (fallback : ℕ) {u : PlaneSite} (hu : u ∈ A) :
    distance A fallback (planeEmbed u) = 0 := by
  simp only [distance, dite_eq_left (show A.Nonempty from ⟨u, hu⟩)]
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ hu).trans
    (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]))

theorem le_distance (x : Site) (h : ∀ u ∈ A, r ≤ latticeRadius (x - planeEmbed u)) :
    r ≤ distance A r x := by
  simp only [distance]
  split
  · exact Finset.le_inf' _ _ h
  · exact le_rfl

theorem distance_bounded {o : Site} {d : ℕ}
    (ha : ∀ u ∈ A, latticeRadius (planeEmbed u - o) ≤ d)
    (x : Site) (hx : distance A r x < r) :
    latticeRadius (x - o) ≤ distance A r x + d := by
  simp only [distance] at hx ⊢
  split
  · rename_i h
    obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_inf' h (fun i => latticeRadius (x - planeEmbed i))
    rw [he]
    exact (radius_triangle x _ o).trans (Nat.add_le_add_left (ha u hu) _)
  · rename_i h
    rw [dite_eq_right h] at hx
    exact (lt_irrefl _ hx).elim

variable {n : ℕ}

theorem edge_length (i j : ↥(box n)) (h : boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0) :
    latticeRadius (j.val - i.val) ≤ 1 := by
  by_contra! hl
  obtain ⟨h₁, h₂⟩ := IsingI.Harnack.cut i.val 1 i j
    (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; decide) hl
  exact h.elim (fun e => e h₁) (fun e => e h₂)

theorem edge_bound (f : Height) (i j : ↥(box n)) (h : boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0) :
    f i.val ≤ f j.val + 1 ∧ f j.val ≤ f i.val + 1 :=
  ⟨(f.lipschitz _ _).trans (Nat.add_le_add_left (edge_length j i h.symm) _),
    (f.lipschitz _ _).trans (Nat.add_le_add_left (edge_length i j h) _)⟩

end Height

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z Y : Finset ↥(box n)}

/-- Coordinates on the zero plane retain their original vertex labels. -/
theorem exists_planeSite {i : ↥(box n)} (hi : i ∈ plane n) :
    ∃ u ∈ planeBox n, planeEmbed u = i.val := by
  let u : PlaneSite := ![i.val 1, i.val 2]
  have he : planeEmbed u = i.val := by
    funext j
    fin_cases j
    · exact (foldedBox_mem_plane.mp hi).symm
    · rfl
    · rfl
  exact ⟨u, mem_planeBox.mpr (he.symm ▸ i.property), he⟩

theorem Screen.strip_mem (L : Layout n k U V M) (B : Screen M E Z Y)
    {u : PlaneSite} (hu : u ∈ E) {i : ↥(box n)} (he : planeEmbed u = i.val) :
    i ∈ B.support L :=
  Finset.mem_union_left _ ((mem_planeBlock_iff _ _).mpr ⟨⟨u, hu⟩, he⟩)

/-- A region specified by a range of heights gives a valid exchange cut.
A vertex at the crossing level belongs to the pins, to the strip, or to
one of the two reflected shell records. -/
def cutOfHeight (L : Layout n k U V M) (B : Screen M E Z Y)
    (f : Height) (P : ℕ → Prop) (r : ℕ)
    (hedge : ∀ a b : ℕ, P a → ¬ P b → a ≤ b+1 → b ≤ a+1 → a = r)
    (hu : ∀ i ∈ U, P (f (planeEmbed i)) ∧ f (planeEmbed i) ≠ r)
    (hv : ∀ i ∈ V, ¬ P (f (planeEmbed i)))
    (hm : ∀ i ∈ M, P (f (planeEmbed i)) → i ∈ E)
    (hz : ∀ i ∈ Z, P (f i.val) → i ∈ Y)
    (hy : ∀ i ∈ upper n, f i.val = r → i ∈ Y) :
    ShellCut L B where
  region := {i | P (f i.val)}
  reflected i := by simp only [Set.mem_ofPred_eq, foldedBox_flip_val, f.reflected]
  left i := (hu i.val i.prop).1
  right i := hv i.val i.prop
  middle i hi := B.strip_mem L (hm i.val i.prop hi) rfl
  top i hi h := Finset.mem_union_right _ (hz i hi h)
  crosses i hi j hj h := by
    obtain ⟨h₁, h₂⟩ := f.edge_bound i j h
    have he : f i.val = r := hedge _ _ hi hj h₁ h₂
    rcases lt_trichotomy 0 (i.val 0) with hx | hx | hx
    · exact Or.inr (Or.inl (Finset.mem_union_right _ (hy i (foldedBox_mem_side.mpr hx) he)))
    · obtain ⟨u, hbox, hu'⟩ := exists_planeSite (foldedBox_mem_plane.mpr hx.symm)
      have hp : P (f (planeEmbed u)) := by rw [hu']; exact hi
      rcases L.covers hbox with h | h | h | h
      · exact Or.inl ((mem_planeBlock_iff L.pins _).mpr ⟨⟨u,h⟩, hu'⟩)
      · exact ((hu u h).2 (by rw [hu', he])).elim
      · exact (hv u h hp).elim
      · exact Or.inr (Or.inl (B.strip_mem L (hm u h hp) hu'))
    · have hn : (foldedBox n 0).flip i ∈ upper n := by
        simpa [upper, reflectSite_apply] using hx
      have hf : f ((foldedBox n 0).flip i).val = r := by
        rw [foldedBox_flip_val, f.reflected, he]
      exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ (hy _ hn hf))))

end UniqueCFT.Record
end
