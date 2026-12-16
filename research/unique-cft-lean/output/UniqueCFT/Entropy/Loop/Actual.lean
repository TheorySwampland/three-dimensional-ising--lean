module

public import UniqueCFT.Entropy.Loop.Segment

/-! The concrete entropy loop on the sampled lattice. All four segment
lengths and the full annulus are identified at finite mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Geometry Metric Set

variable {R r : ℝ} {S : Finset Site → ℝ}

theorem Gap.base (h : Gap (R + r) r) :
    loopQuarter R r 1 ∪ loopQuarter R r (-1) =
      (pair (long₁ (R+r) r) (long₂ (R+r) r)).base := h.overlap.symm

/-- Loop from quarter sweeps and the common rotations of a single
moving disk. Every entropy in the loop is the same placement average. -/
def actual (S : Finset Site → ℝ) (h : Gap (R + r) r) : LoopEntropy ℂ where
  S := planeReading S
  pure := planeReading_pure _
  F := entropy S (R+r) r
  inside := closedBall 0 R
  outside := (ball 0 (R + 2*r))ᶜ
  U := loopQuarter R r 1
  V := loopQuarter R r (-1)
  gap₁ := (pair (long₁ (R+r) r) (long₂ (R+r) r)).left
  gap₂ := (pair (long₁ (R+r) r) (long₂ (R+r) r)).right
  cover := by
    rw [h.base, pair_both, h.cover, add_sub_cancel_right, show R + r + r = R + 2*r by ring]
    ext
    simp only [mem_sdiff, mem_compl_iff, mem_union]
    tauto
  short₁ := by
    rw [planeReading_eq (window_loopQuarter _ _ _), entropy, region, path₀ h.large]
    rfl
  short₂ := by
    have he := entropy_eq S (R+r) r (8 * angleWidth) (12 * angleWidth)
    rw [region, path₂ h.large, show 12 * angleWidth - 8 * angleWidth = 4 * angleWidth by ring] at he
    rw [planeReading_eq (window_loopQuarter _ _ _)]
    exact he
  long₁ := by
    rw [h.base, pair_left, long₁, planeReading_eq (window _ _ _ _)]
    rfl
  long₂ := by
    rw [h.base, pair_right, long₂, planeReading_eq (window _ _ _ _), entropy_eq,
      show 20 * angleWidth - 8 * angleWidth = 12 * angleWidth by ring]
  piece := piece (R+r) r
  steps := fun _ hj => h.steps S hj

theorem actual_placed (S : Finset Site → ℝ) (h : Gap (R + r) r) : (actual S h).Placed S R r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem actual_positive (hs : Submodular S) (h : Gap (R + r) r) : (actual S h).Positive := by
  constructor
  · change 0 ≤ conditional (planeReading S) (loopQuarter R r 1 ∪ loopQuarter R r (-1)) _ _
    rw [h.base]
    exact pair_nonneg hs (window _ _ _ _) (window _ _ _ _)
  · exact fun _ _ => piece_nonneg hs _ _ _

/-- The exact disk sum in terms of a single short angular increment
and the finite collection of separated information terms. -/
theorem actual_sum {b : ℝ} (hb : SiteBound S b) (h : Gap (R + r) r) :
    diskCost S R + diskCost S (R + 2 * r) =
      16 * (entropy S (R+r) r (4 * angleWidth) - entropy S (R+r) r (3 * angleWidth)) +
        (actual S h).observable := by
  have ht := (actual S h).disk_sum
  have hr : 0 < R := by linarith [h.pos, h.margin]
  change planeReading S (closedBall 0 R) + planeReading S ((ball 0 (R + 2*r))ᶜ)ᶜ = _ at ht
  rw [compl_compl, planeReading_inner hb hr, planeReading_eq (window_ball _ _)] at ht
  exact ht

end UniqueCFT.Entropy.Sweep.ArcLoop
end
