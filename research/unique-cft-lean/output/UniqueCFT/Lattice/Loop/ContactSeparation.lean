module

public import UniqueCFT.Lattice.Loop.ContactBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two end additions to an angular segment have disjoint closures.
A point at distance at most the disk radius from both end centers must
be strictly inside every intermediate disk. The annular closing pair
uses opposite quadrants instead.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric UniqueCFT.Geometry

variable {d r a b c e θ : ℝ} {z : ℂ}

theorem Gap.close_closed (h : Gap d r) (hu : b - a ≤ π + π / 2)
    (ha : dist z (orbit d a) ≤ r) (hb : dist z (orbit d b) ≤ r) :
    b - a < π / 2 := by
  have ht : dist (orbit d a) (orbit d b) ≤ 2 * r := by
    linarith only [ha,hb,dist_triangle_left (orbit d a) (orbit d b) z,dist_comm z (orbit d a)]
  have hs := pow_le_pow_left₀ dist_nonneg ht 2
  rw [chord_sq h.large] at hs
  by_contra! hn
  have hc := cos_nonpos_of_pi_div_two_le_of_le hn hu
  linarith only [hs,h.spaced,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hc]

theorem Gap.interior_hit (h : Gap d r) (hu : b - a ≤ π + π / 2)
    (ha : dist z (orbit d a) ≤ r) (hb : dist z (orbit d b) ≤ r)
    (hθ : θ ∈ Ioo a b) : dist z (orbit d θ) < r := by
  have hc := h.close_closed hu ha hb
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.2)
    (by linarith only [hc,hθ.1,pi_pos])
  have hq := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1)
    (by linarith only [hc,hθ.2,pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ.1.trans hθ.2))
    (by linarith only [hc,pi_pos])
  have hw : sin (b-a) < sin (b-θ) + sin (θ-a) := by
    have hv := cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0:ℝ))
      (show θ-a ≤ π/2 by linarith only [hc,hθ.2]) (sub_pos.mpr hθ.1)
    rw [cos_zero] at hv
    rw [show b-a = (b-θ)+(θ-a) by ring, sin_add]
    exact add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right hp hv)
      (mul_le_of_le_one_left hq.le (cos_le_one _))
  have hz : 0 < ‖z‖^2 + d^2 - r^2 := by
    linarith only [sq_nonneg ‖z‖,h.spaced,sq_nonneg r]
  have hi {t : ℝ} (ht : dist z (orbit d t) ≤ r) :
      ‖z‖^2 + d^2 - r^2 ≤ 2*d*projection z t := by
    have he := pow_le_pow_left₀ dist_nonneg ht 2
    rw [distance_sq] at he
    linarith only [he]
  have he : sin (b-a) * (2*d*projection z θ) =
      sin (b-θ) * (2*d*projection z a) + sin (θ-a) * (2*d*projection z b) := by
    simp only [sin_sub,projection]
    ring
  rw [h.near_iff,← mul_lt_mul_iff_right₀ hs,he]
  apply (mul_lt_mul_of_pos_right hw hz).trans_le
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hi ha) hp.le)
    (mul_le_mul_of_nonneg_left (hi hb) hq.le)

theorem Gap.separate_ends (h : Gap d r) (hab : a ≤ b) (hbc : b < c) (hce : c ≤ e)
    (hu : e - a ≤ π + π/2) :
    Disjoint (closure (region d r a c \ region d r b e))
      (closure (region d r b e \ region d r a c)) := by
  have hl : region d r a c \ region d r b e ⊆ region d r a b := by
    rw [← join d r hab hbc.le]
    exact fun _ hz => hz.1.resolve_right fun he => hz.2 (mono le_rfl hce he)
  have hr : region d r b e \ region d r a c ⊆ region d r c e := by
    rw [← join d r hbc.le hce]
    exact fun _ hz => hz.1.resolve_left fun he => hz.2 (mono hab le_rfl he)
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨θ,hθ,ha⟩ := closed_hit hab (closure_mono hl hz)
  obtain ⟨φ,hφ,hb⟩ := closed_hit hce (closure_mono hr hw)
  obtain ⟨t,ht,ht'⟩ := exists_between hbc
  have hh : z ∈ region d r b e :=
    mem.mpr ⟨t,⟨ht.le,ht'.le.trans hce⟩,h.interior_hit
      (by linarith only [hu,hφ.2,hθ.1]) ha hb ⟨hθ.2.trans_lt ht,ht'.trans_le hφ.1⟩⟩
  exact closure_minimal (show region d r a c \ region d r b e ⊆ (region d r b e)ᶜ
    from fun _ hz => hz.2) (region_open _ _ _ _).isClosed_compl hz hh

theorem Gap.piece_separated (h : Gap d r) {j : ℕ} (hj : j ∈ Finset.Ico 4 12) :
    Disjoint (closure (piece d r j).left) (closure (piece d r j).right) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  have hp := angleWidth_pos
  refine h.separate_ends hp.le ?_ ?_ ?_
  · exact lt_mul_of_one_lt_left hp (by exact_mod_cast (show 1 < j by omega))
  · linarith only [hp]
  have hh := mul_le_mul_of_nonneg_right (show (j+1:ℝ) ≤ 12 by exact_mod_cast hu) hp.le
  unfold angleWidth at *
  linarith only [hh]

theorem Gap.closed_quarter (h : Gap d r) :
    Disjoint (closure (region d r (4*angleWidth) (8*angleWidth)))
      (closure (region d r (12*angleWidth) (16*angleWidth))) := by
  have hp := angleWidth_pos
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨θ,hθ,ha⟩ := closed_hit (by linarith) hz
  obtain ⟨φ,hφ,hb⟩ := closed_hit (by linarith) hw
  unfold angleWidth at hθ hφ
  have hh := h.close_closed (by linarith only [hθ.1,hφ.2]) ha hb
  linarith only [hh,hθ.2,hφ.1]

theorem Gap.gap_separated (h : Gap d r) :
    Disjoint (closure (long₁ d r \ long₂ d r)) (closure (long₂ d r \ long₁ d r)) := by
  apply h.closed_quarter.mono
  · apply closure_mono
    rw [long₁_eq h.large,long₂_eq h.large,region,path₁ h.large]
    intro z hz
    simp only [arc,neg_neg,swept_union,mem_sdiff,mem_union] at hz
    tauto
  apply closure_mono
  rw [long₁_eq h.large,long₂_eq h.large,region,path₃ h.large]
  intro z hz
  simp only [arc,neg_neg,swept_union,mem_sdiff,mem_union] at hz
  tauto

end UniqueCFT.Entropy.Sweep.ArcLoop
end
