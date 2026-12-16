module

public import UniqueCFT.Entropy.Isolated.LatticeWindow
public import UniqueCFT.Entropy.Isolated.LatticeMerge
public import UniqueCFT.Entropy.Isolated.Tube
public import UniqueCFT.Entropy.Notch.Shape
public import UniqueCFT.Entropy.TubeCost
import Mathlib.Tactic.Ring

/-! Consecutive capped cells form a longer capped window, and the
prefix meets its next cell in exactly one disk. These are geometric
identities before averaging over the shared lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set

variable {S : Finset Site → ℝ} {R L : ℝ} {n : ℕ}

theorem window_cap (R L : ℝ) : Window (capWindow (2*R) L) :=
  ⟨(open_capWindow _ _).measurableSet,Notch.cap_bounded _ _⟩

theorem cap_origin (R L : ℝ) :
    capWindow (2*R) L = (fun z => z - (R:ℂ)*Complex.I) ⁻¹' tube R 0 L := by
  simpa only [zero_add,atX_zero] using (preimage_tube R 0 L).symm

theorem average_cap (hs : TranslationInvariant S) (R L : ℝ) :
    average S (capWindow (2*R) L) = cost S R L := by
  apply average_translate hs (window_tube R 0 L) (window_cap R L) (-((R:ℂ)*Complex.I))
  intro z
  rw [cap_origin,mem_preimage,sub_eq_neg_add]

theorem cap_union (R : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    capWindow (2*R) a ∪ atX a (capWindow (2*R) b) = capWindow (2*R) (a+b) := by
  rw [cap_origin,← preimage_tube,← preimage_union,tube_union ha le_rfl
    (le_add_of_nonneg_right hb),← cap_origin]

theorem cap_inter (R : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    capWindow (2*R) a ∩ atX a (capWindow (2*R) b) = atX a (capWindow (2*R) 0) := by
  rw [cap_origin,← preimage_tube,← preimage_inter,tube_inter ha
    (le_add_of_nonneg_right hb),← preimage_tube,add_zero]

theorem series_cap (hL : 0 < L) (hn : 0 < n) :
    series (fun i : ℕ => atX (i*L) (capWindow (2*R) L)) n = capWindow (2*R) (n*L) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rcases n.eq_zero_or_pos with h | h
    · subst n; simp [series_succ]
    rw [series_succ,ih h,cap_union R (mul_nonneg (Nat.cast_nonneg n) hL.le) hL.le,
      Nat.cast_succ,add_mul,one_mul]

theorem average_cap_inter (hs : TranslationInvariant S) (hL : 0 < L) (n : ℕ) :
    average S (capWindow (2*R) (n*L) ∩ atX (n*L) (capWindow (2*R) L)) = diskCost S R := by
  rw [cap_inter R (mul_nonneg (Nat.cast_nonneg n) hL.le) hL.le,
    average_atX hs _ (window_cap R 0),average_cap hs,cost_zero]

end UniqueCFT.Entropy.Isolated
end
