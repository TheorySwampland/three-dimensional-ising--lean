module

public import UniqueCFT.Observation.TilingGrid

/-! Buffer zones for local observations. A five-radius neighborhood of
an ordinary cell remains in its own layer. In particular, its actual
local observation also avoids the outer strip revealed at the start. -/

@[expose] public section
namespace UniqueCFT.Observation.Tiling

open Finset

/-- A coordinate displacement of at most D grid units. -/
def Near (z : Index) (D : ℕ) (w : Index) : Prop :=
  ∀ i, -(D : ℤ) ≤ w i - z i ∧ w i - z i ≤ D

instance (z : Index) (D : ℕ) (w : Index) : Decidable (Near z D w) := by
  unfold Near
  infer_instance

variable {z w : Index} {N M k D n : ℕ}

theorem Near.refl (z : Index) (D : ℕ) : Near z D z :=
  fun _ => by omega

theorem Near.symm (h : Near z D w) : Near w D z := by
  intro i
  have := h i
  omega

theorem Near.mono (h : Near z D w) {D' : ℕ} (hD : D ≤ D') : Near z D' w := by
  intro i
  have := h i
  omega

theorem Near.mem_box_add (h : Near z D w) (hz : z ∈ box n) : w ∈ box (n + D) := by
  apply mem_box.mpr
  intro i
  have := h i
  have := mem_box.mp hz i
  omega

theorem ordinary_outer (hz : z ∈ ordinary N M k) :
    z ∈ box (outer N k - 5 * M) :=
  (mem_sdiff.mp hz).1

theorem ordinary_inner (hz : z ∈ ordinary N M (k + 1)) :
    z ∉ box (N + 5 * M) := by
  intro h
  apply (mem_sdiff.mp hz).2
  have ha := ordinary_subset _ _ _ hz
  rw [layer_succ] at ha
  have hb := (mem_sdiff.mp ha).1
  simp only [innerCut, Nat.succ_ne_zero, ↓reduceIte]
  rcases le_total (2 * N) (N + 5 * M) with he | he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

/-- The mesh does not change anywhere in the five-radius buffer. -/
theorem near_mem_layer (hz : z ∈ ordinary N M k) (hw : Near z (5 * M) w) :
    w ∈ layer N k := by
  have ho := ordinary_outer hz
  have hp := mem_box.mp ho 0
  have hb : w ∈ box (outer N k) :=
    box_mono (show outer N k - 5 * M + 5 * M ≤ outer N k by omega) (hw.mem_box_add ho)
  apply mem_sdiff.mpr
  refine ⟨hb, ?_⟩
  cases k with
  | zero => simp [inner]
  | succ k =>
    intro hi
    exact ordinary_inner hz (hw.symm.mem_box_add (by simpa [inner] using hi))

/-- Every neighbor touching the local observation has a four-radius
buffer to the outer face of its layer. -/
theorem near_mem_outer_buffer (hz : z ∈ ordinary N M k) (hw : Near z M w) :
    w ∈ box (outer N k - 4 * M) := by
  have ho := ordinary_outer hz
  have hp := mem_box.mp ho 0
  exact box_mono (by omega) (hw.mem_box_add ho)

/-- In a finite observation, freeze the outermost two radii at the start. -/
def frozen (N M K : ℕ) : Finset Position :=
  (grid N K).filter fun p => p.1 = K ∧ p.2 ∉ box (outer N K - 2 * M)

theorem near_not_frozen {K : ℕ} (hz : z ∈ ordinary N M k) (hw : Near z M w) :
    (k, w) ∉ frozen N M K := by
  intro h
  obtain ⟨_, he, hn⟩ := mem_filter.mp h
  change k = K at he
  subst K
  exact hn (box_mono (by omega) (near_mem_outer_buffer hz hw))

end UniqueCFT.Observation.Tiling
