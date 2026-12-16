module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The old windows fit strictly inside the flared room. Within the
central strip, the two opposite circular faces give a quadratic bound
for the excess depth on either side of the gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

variable {p : Track} {B U V : Set ℂ} {q : ℝ} {z w : ℂ}
  (h : Vertical p B U V)

include h in
theorem narrow_depth (hz : z ∈ closure (U ∪ B ∪ V))
    (hx : |z.re| ≤ p.ρ/4) (j : Bool) :
    rise p j z ≤ p.ρ/16384 := by
  have hr := radius_lower p j
  have hi := (h.locality z hx).mp hz
  have hy : rise p j z ≤ 4*p.ρ := by
    cases j
    · exact (le_abs_self _).trans hi.1
    change -p.ρ-z.im ≤ _
    linarith only [(abs_le.mp hi.1).1,p.size]
  have hd := (sq_le_sq₀ (radius_pos p j).le dist_nonneg).mpr (h.closure_focus hz hx j)
  rw [← sub_nonneg,focus_sq] at hd
  by_contra! hn
  have hp : 0 ≤ rise p j z := by linarith only [hn,p.size]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at ht
  linarith only [hd,ht,mul_le_mul_of_nonneg_right hy hp,mul_le_mul_of_nonneg_right hr hp,
    mul_lt_mul_of_pos_left hn p.size,mul_nonneg p.size.le hp]

include h

theorem thick_room (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hz : z ∈ closure (U ∪ B ∪ V)) (hd : dist w z < margin p q) :
    w ∈ core p q := by
  have hq : 0 < q := by linarith only [hl,p.size]
  have hw : ‖w‖ < 9*p.ρ := by
    have ht := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [ht,h.bound z hz,hd,margin_small p q,hs,p.size]
  refine ⟨(Complex.abs_re_le_norm w).trans_lt (hw.trans_le ?_),?_⟩
  · linarith only [hq,p.size]
  by_cases hx : |z.re| ≤ p.ρ/4
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    have h₁ : z.im ≤ p.ρ/16384 := h.narrow_depth hz hx false
    have h₂ : -p.ρ-z.im ≤ p.ρ/16384 := h.narrow_depth hz hx true
    have hh := Complex.abs_im_le_norm (w-z)
    rw [Complex.sub_im,← dist_eq_norm] at hh
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,(abs_le.mp hh).1,(abs_le.mp hh).2,hd,
      margin_small p q,hl,p.size]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have ha := (abs_sub_abs_le_abs_sub z.re w.re).trans (re_lip z w)
  rw [dist_comm] at ha
  rw [abs_lt]
  constructor <;> linarith only [(abs_le.mp (Complex.abs_im_le_norm w)).1,
    (abs_le.mp (Complex.abs_im_le_norm w)).2,hw,ha,hd,margin_small p q,hs,
    lt_of_not_ge hx,hq,p.size]

theorem whole_room (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    closure (U ∪ B ∪ V) ⊆ room p q := by
  intro z hz
  have hq : 0 < q := by linarith only [hl,p.size]
  exact Or.inl (h.thick_room hl hs hz ((dist_self z).trans_lt (margin_pos p hq)))

theorem support_room (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hz : z ∈ (h.line q hq).support) : z ∈ room p q := by
  rcases hz with (hu|hv)|he
  · exact h.whole_room hl hs (subset_closure (Or.inl (Or.inl hu)))
  · exact h.whole_room hl hs (subset_closure (Or.inr hv))
  exact by_contra he.2

theorem deep (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    (h.line q hq).gate.separated (h.line q hq).hole ((h.line q hq).U ∪ (h.line q hq).B)ᶜ := by
  right
  intro z hz _
  have hc : z ∈ closure (U ∪ B ∪ V) := by_contra fun hh => hz (Or.inr hh)
  refine ⟨(h.bound z hc).trans ?_,?_⟩
  · change 8*p.ρ ≤ 1024*p.ρ
    linarith only [p.size]
  intro w hw _
  exact le_of_not_gt fun he => hw (Or.inl (h.thick_room hl hs hc ((dist_comm w z).trans_lt he)))

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
