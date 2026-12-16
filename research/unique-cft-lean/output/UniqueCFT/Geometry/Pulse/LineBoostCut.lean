module

public import UniqueCFT.Geometry.Pulse.LineBoostBox
import Mathlib.Tactic.Linarith

/-! Separation of a thickened planar probe from the final lower cut.
In the center the second null coordinate is high. Outside this center
the transverse margin supplies the strict spacelike inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a r A L d W H : ℝ} {k : ℝ → ℝ}

private theorem line_far {w u v : ℝ} (hw : 0 < W) (hd : d < W)
    (hu : u < d) (hv : 0 ≤ v) (he : W ≤ |w|) :
    0 < (u-W) * (u-v) + w^2 := by
  have h₁ := pow_le_pow_left₀ hw.le he 2
  rw [sq_abs] at h₁
  have h₂ := mul_nonneg (sub_nonneg.mpr (hu.trans hd).le) hv
  have h₃ := mul_lt_mul_of_pos_left (hu.trans hd) hw
  nlinarith only [h₁,h₂,h₃,sq_nonneg u]

theorem line_cut_spacelike (hw : 0 < W) (hd : d < W)
    (hk : ∀ b, 0 ≤ k b) (hh : ∀ b, A ≤ b → b ≤ L-A → W ≤ k b)
    {z : ℂ} (hz : z.im < d) (hx : A+W < z.re) (hx' : z.re < L-A-W) (b : ℝ) :
    spacelike (plane z) (W,b,k b) := by
  change 0 < (z.im-W) * (z.im-k b) + (z.re-b)^2
  rcases lt_or_ge b A with h | h
  · exact line_far hw hd hz (hk b) (le_trans (by linarith only [hx,h]) (le_abs_self _))
  rcases le_or_gt b (L-A) with h' | h'
  · exact add_pos_of_pos_of_nonneg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hz.trans hd))
        (sub_neg.mpr ((hz.trans hd).trans_le (hh b h h')))) (sq_nonneg _)
  · exact line_far hw hd hz (hk b) (le_trans (by linarith only [hx',h']) (neg_le_abs _))

theorem line_lower_exterior (hw : 0 < W) (hd : d < W)
    (hk : ∀ b, 0 ≤ k b) (hh : ∀ b, A ≤ b → b ≤ L-A → W ≤ k b) (t : ℝ) :
    shiftRail W ⁻¹' region k ⊆ develop ((closure
      (lineBox (A+2*W-d) (-t-d) ((L-2*(A+2*W))+2*d) (t+2*d)))ᶜ) := by
  let U := lineBox (A+2*W-d) (-t-d) ((L-2*(A+2*W))+2*d) (t+2*d)
  have hi : develop U ⊆ shiftRail W ⁻¹' opposite k := by
    apply develop_below (isOpen_lineBox _ _ _ _)
    · rintro z ⟨_,_,_,hz⟩
      linarith only [hz,hd]
    · rintro z ⟨hx,hx',_,hz⟩
      exact line_cut_spacelike hw hd hk hh (by linarith only [hz])
        (by linarith only [hx,hd]) (by linarith only [hx',hd])
  rw [develop_exterior]
  refine interior_maximal ?_ ((isOpen_region _).preimage (continuous_shiftRail _))
  intro p hp q hq
  exact (shiftRail_spacelike W p q).mp (spacelike_opposite hp (hi hq))

theorem line_boost_lower (hr : 0 < r) (hd : d < a/r) (hH : a/r ≤ r*H)
    (j : Rails a L) (hk : ∀ b, a ≤ j.k b)
    (hh : ∀ b, A ≤ b → b ≤ L-A → a+H ≤ j.k b) (t : ℝ) :
    boost r '' j.lower ⊆ develop ((closure
      (lineBox (A+2*(a/r)-d) (-t-d) ((L-2*(A+2*(a/r)))+2*d) (t+2*d)))ᶜ) := by
  have hw := div_pos j.pos hr
  have hk' (b : ℝ) : 0 ≤ (r • j.k) b := mul_nonneg hr.le (j.pos.le.trans (hk b))
  have hh' (b : ℝ) (hb : A ≤ b) (hb' : b ≤ L-A) : a/r ≤ (r • j.k) b :=
    hH.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left j.pos.le).trans (hh b hb hb')) hr.le)
  refine Set.Subset.trans ?_ (line_lower_exterior hw hd hk' hh' t)
  rintro _ ⟨p,hp,rfl⟩
  have he : shiftRail (a/r) (boost r p) = boost r (shiftRail a p) := by
    simp only [shiftRail,boost,sub_div]
  rw [mem_preimage,he,← boost_region hr]
  exact ⟨_,hp,rfl⟩

end UniqueCFT.Geometry.Pulse
end
