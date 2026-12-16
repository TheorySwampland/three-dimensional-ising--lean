module

public import UniqueCFT.Entropy.Loop.Placement
public import UniqueCFT.Entropy.Loop.Chord

/-! Eight measured mixed differences of the moving sector. The left
and right additions are actual disjoint windows and all readings come
from the same averaged lattice entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Geometry

/-- The common part is retained while the disjoint differences represent
the two endpoint changes. -/
def pair (A B : Set ℂ) : Segment ℂ where
  base := A ∩ B
  left := A \ B
  right := B \ A

theorem pair_left (A B : Set ℂ) : (pair A B).base ∪ (pair A B).left = A := by
  simp only [pair]
  ext
  simp only [mem_union, mem_sdiff, mem_inter_iff]
  tauto

theorem pair_right (A B : Set ℂ) : (pair A B).base ∪ (pair A B).right = B := by
  rw [pair, inter_comm]
  exact pair_left B A

theorem pair_both (A B : Set ℂ) :
    (pair A B).base ∪ (pair A B).left ∪ (pair A B).right = A ∪ B := by
  rw [pair_left, pair]
  ext
  simp only [mem_union, mem_sdiff]
  tauto

theorem pair_nonneg {S : Finset Site → ℝ} {A B : Set ℂ} (hs : Submodular S)
    (ha : Window A) (hb : Window B) : 0 ≤ (pair A B).info (planeReading S) := by
  rw [Segment.info, conditional, pair_both, pair_left, pair_right, pair, planeReading_eq ha,
    planeReading_eq hb, planeReading_eq (ha.union hb), planeReading_eq (ha.inter hb)]
  linarith only [average_submodular hs ha hb]

variable {d r a b c e : ℝ}

/-- Intersection of two overlapping angular sweeps, including the cap
at either endpoint of their common interval. -/
theorem Gap.inter (h : Gap d r) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (hu : e - a ≤ π + π / 2) :
    region d r a c ∩ region d r b e = region d r b c := by
  refine Subset.antisymm ?_ (subset_inter (mono hab le_rfl) (mono le_rfl hce))
  intro z hz
  obtain ⟨θ, hθ, h₁⟩ := mem.mp hz.1
  obtain ⟨φ, hφ, h₂⟩ := mem.mp hz.2
  apply mem.mpr
  rcases le_total b θ with ht | ht
  · exact ⟨θ, ⟨ht, hθ.2⟩, h₁⟩
  exact ⟨b, ⟨le_rfl, hbc⟩, h.intermediate (by linarith [hφ.2, hθ.1]) h₁ h₂ ⟨ht, hφ.1⟩⟩

theorem overlap_union (d r : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    region d r a c ∪ region d r b e = region d r a e := by
  apply Subset.antisymm (union_subset (mono le_rfl hce) (mono hab le_rfl))
  rw [← join d r hab (hbc.trans hce)]
  exact union_subset_union (mono le_rfl hbc) Subset.rfl

def piece (d r : ℝ) (j : ℕ) : Segment ℂ :=
  pair (region d r 0 (j * angleWidth)) (region d r angleWidth ((j + 1 : ℝ) * angleWidth))

theorem piece_nonneg {S : Finset Site → ℝ} (hs : Submodular S) (d r : ℝ) (j : ℕ) :
    0 ≤ (piece d r j).info (planeReading S) :=
  pair_nonneg hs (window _ _ _ _) (window _ _ _ _)

theorem Gap.steps (h : Gap d r) (S : Finset Site → ℝ) {j : ℕ} (hj : j ∈ Finset.Ico 4 12) :
    (piece d r j).Steps (planeReading S) (fun i => entropy S d r (i * angleWidth)) j := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
  have hp := angleWidth_pos
  have ha : angleWidth ≤ (j : ℝ) * angleWidth :=
    le_mul_of_one_le_left hp.le (by exact_mod_cast (show 1 ≤ j by omega))
  have hb : (j : ℝ) * angleWidth ≤ (j + 1 : ℝ) * angleWidth := by linarith
  have hc : (j + 1 : ℝ) * angleWidth - 0 ≤ π + π / 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (j + 1 : ℝ) ≤ 12 by exact_mod_cast hu) hp.le
    unfold angleWidth at *
    linarith only [hh]
  constructor
  · change planeReading S (region d r 0 _ ∩ region d r angleWidth _) = _
    rw [h.inter hp.le ha hb hc, planeReading_eq (window _ _ _ _), entropy_eq,
      Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_mul, one_mul]
  · rw [piece, pair_left, planeReading_eq (window _ _ _ _)]
    rfl
  · rw [piece, pair_right, planeReading_eq (window _ _ _ _), entropy_eq]
    ring_nf
  · rw [piece, pair_both, overlap_union d r hp.le ha hb, planeReading_eq (window _ _ _ _)]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl

end UniqueCFT.Entropy.Sweep.ArcLoop
end
