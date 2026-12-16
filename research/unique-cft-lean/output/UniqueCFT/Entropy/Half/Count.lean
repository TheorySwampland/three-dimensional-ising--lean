module

public import UniqueCFT.Entropy.Half.Tip
public import UniqueCFT.Entropy.Half.Read
public import UniqueCFT.Entropy.SweepShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uncovered microscopic part has a uniform site bound, independent
of the frame translation. This gives a logarithmic information bound
with at most two tips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open MeasureTheory Sweep Finset Real

variable {ω : Circle × ℂ} {A B U : Finset Site} {T F : Finset ℂ} {d L e : ℝ}

theorem site_count (ω : Circle × ℂ) (A : Finset Site) (t : ℂ) (d : ℝ) :
    (A.filter fun i => ‖position ω i - t‖ < 256 * d).card ≤ (box (512 * d)).card := by
  let G := A.filter fun i => ‖position ω i - t‖ < 256 * d
  rcases G.eq_empty_or_nonempty with h | h
  · change G.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  obtain ⟨o,ho⟩ := h
  refine Finset.card_le_card_of_injOn (fun i => i - o) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)
  intro i hi
  apply mem_box_of_norm_le
  have he := dist_triangle_right (position ω i) (position ω o) t
  simp only [dist_eq_norm] at he
  have hx : position ω i - position ω o = rotation ω.1 (embed (i - o)) := by
    rw [map_sub, map_sub]
    simp only [position, map_add, add_sub_add_right_eq_sub]
  rw [hx, LinearIsometryEquiv.norm_map] at he
  linarith only [he,(mem_filter.mp hi).2,(mem_filter.mp ho).2]

theorem Tipped.small (h : Tipped (position ω) A B T L) (hF : Mesh F)
    (hd : 1 ≤ d) (hL : 0 < L) (U : Finset Site) :
    (A \ records (position ω) U A (usable (position ω) B T F d L)).card ≤
      T.card * (box (512 * d)).card := by
  let E := fun t => A.filter fun i => ‖position ω i - t‖ < 256 * d
  have hh : A \ records (position ω) U A (usable (position ω) B T F d L) ⊆ T.biUnion E := by
    intro i hi
    obtain ⟨t,ht,hu⟩ := h.cover hF hd hL hi
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hu⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  simpa only [Finset.sum_const, smul_eq_mul] using
    (Finset.sum_le_sum (s := T) (fun t _ => site_count ω A t d))

def tipCost (F : Finset ℂ) (d e : ℝ) :=
  (4 : ℝ) * (box (512 * d)).card * log 2 + 2 * levelCost * F.card * (3 * e)

theorem tipCost_nonneg (F : Finset ℂ) (d : ℝ) (he : 0 ≤ e) : 0 ≤ tipCost F d e := by
  have h₁ := levelCost_pos
  have h₂ := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  unfold tipCost
  positivity

theorem Tipped.info_le (h : Tipped (position ω) A B T L) (ht : T.card ≤ 2)
    (ν : ProbabilityMeasure (Site → Bool)) (hF : Mesh F) (he : 0 ≤ e) (hd : 1 ≤ d)
    (hL : 0 < L) (hA : A ⊆ U) (hB : B ⊆ U) (hab : Disjoint A B)
    (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d) :
    cmi (finiteEntropy ν U) A ∅ B ≤ tipCost F d e * (1 + log (2 + L)) := by
  let J := usable (position ω) B T F d L
  let W := records (position ω) U A J
  have hu := read_cover ν hb (zero_le_one.trans hd) hA hB hab
    (J := J) (usable_large hd) usable_far
  have h₁ : ((A \ W).card : ℝ) ≤ 2 * (box (512 * d)).card := by
    exact_mod_cast (h.small hF hd hL U).trans (Nat.mul_le_mul_right _ ht)
  have h₂ : (J.card : ℝ) ≤ 2 * ((levels L : ℝ) * F.card) := by
    exact_mod_cast usable_size.trans (Nat.mul_le_mul_right _ ht)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (levels_le hL)
    (Nat.cast_nonneg F.card)) two_pos.le
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans h₃) (show 0 ≤ 3 * e by positivity)
  have hp := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h₅ := mul_le_mul_of_nonneg_right h₁ hp
  have h₆ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (box (512 * d)).card) hp)
    (log_nonneg (by linarith : 1 ≤ 2 + L))
  unfold tipCost
  change cmi _ _ _ _ ≤ 2 * ((A \ W).card * log 2) + (J.card : ℝ) * (3 * e) at hu
  linarith only [hu,h₄,h₅,h₆]

end UniqueCFT.Entropy.Half
end
