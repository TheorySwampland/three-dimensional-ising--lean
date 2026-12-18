module

public import StressTensor.Affine.Exchange.Input

/-! Re-anchoring at every occupied cell, including those of which only
a boundary fragment is inside the observation domain. The inequality
estimates for distant cells can therefore use genuine anchored tables. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Report.Response.Block (owner)
open StressTensor.Local (doubleIncrement)

variable {D : Finset Site} {s t : ℕ} {o u : Site}

def Occupied (D : Finset Site) (s : ℕ) (x : Site) : Prop :=
  ∃ i ∈ D, owner s (i-x) = 0

theorem occupied_center (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) :
    Occupied D s (center D s o j) := by
  obtain ⟨i,hi,he⟩ := (mem_centers hs ho).mp j.property
  exact ⟨i,hi,by rw [center, owner_sub hs, he, sub_self]⟩

theorem mem_occupied (ho : Occupied D s o) (i : Site) :
    i ∈ centers D s o ↔ ∃ a ∈ D, owner s (a-o) = i := by
  simp only [centers, Finset.mem_insert, Finset.mem_image, or_iff_right_iff_imp]
  exact fun e => e.symm ▸ ho

def anchor (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) :
    Label D s o ≃ Label D s (center D s o j) :=
  Equiv.subtypeEquiv (Equiv.subRight j.val) (by
    intro i
    rw [mem_centers hs ho, mem_occupied (occupied_center hs ho j)]
    have he : (Equiv.subRight j.val) i = i - j.val := rfl
    simp only [center, owner_sub hs, he, sub_left_inj])

theorem anchor_label (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) (a : ↥D) :
    label D s (center D s o j) a = anchor hs ho j (label D s o a) :=
  Subtype.ext (owner_sub hs a.val o j.val)

theorem anchor_origin (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) :
    anchor hs ho j j = origin D s (center D s o j) :=
  Subtype.ext (sub_self j.val)

theorem anchor_center (hs : 0 < s) (ho : o ∈ D) (j i : Label D s o) :
    center D s (center D s o j) (anchor hs ho j i) = center D s o i := by
  change o + s • j.val + s • (i.val-j.val) = o + s • i.val
  rw [smul_sub]
  abel

theorem anchor_visible (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (P : Finset (Label D s o)) :
    visible D (label D s (center D s o j)) (P.map (anchor hs ho j).toEmbedding) =
      visible D (label D s o) P := by
  ext a
  simp [visible, anchor_label hs ho j]

theorem anchor_level (hs : 0 < s) (ho : o ∈ D) (j : Label D s o)
    (lo hi : ℝ) (P : Finset (Label D s o)) :
    level (label D s (center D s o j)) lo hi (P.map (anchor hs ho j).toEmbedding) =
      level (label D s o) lo hi P :=
  level_map _ _ _ _ (Equiv.refl _) _ (anchor_label hs ho j) id (fun _ => Iff.rfl)
    (fun _ => rfl) P

theorem anchor_mixed (ν : CriticalState) (m : Mode) (hs : 0 < m.width s t) (ht : 0 < t)
    (ho : o ∈ D) (hu : u ∈ D) (i : Label D (m.width s t) o) (j : Label D t u) (v : Speed) :
    doubleIncrement (table ν m D s t (label D (m.width s t) o) (label D t u)) i j v =
      mixed ν m D s t (center D (m.width s t) o i) (center D t u j) v := by
  funext σ
  unfold mixed
  rw [← anchor_origin hs ho i, ← anchor_origin ht hu j]
  refine double_relabel _ _ _ _ ?_ i j
  intro P Q
  cases m
  · simp only [table, grid, anchor_visible hs ho i, anchor_visible ht hu j]
  simp only [table, precision, anchor_visible hs ho i, anchor_level ht hu j]

theorem anchor_column (ν : CriticalState) (ht : 0 < t) (hu : u ∈ D)
    (lo hi : ℝ) (j : Label D t u) (v : Speed) :
    column ν D (level (label D t u) lo hi) j v =
      column ν D (level (label D t (center D t u j)) lo hi) (origin D t (center D t u j)) v := by
  rw [← anchor_origin ht hu j, column_apply, column_apply]
  funext σ
  exact average_relabel _ _ _ (fun P => by rw [anchor_level ht hu j]) j

end StressTensor.Affine.Exchange
end
