module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightMove
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightFill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The closed filled wings admit a single strict contraction. At the
shared axis the small upper circle excludes every point of positive
height. Thus the large upper circle can be imposed on either side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Anchor Filter
open scoped Topology

variable {p : Track} {A : Set Bool} {z : ℂ} {i : Bool}

private theorem weak_disk (hz : z ∈ closure (p.solid A)) (j : Bool) :
    Vertical.radius p j ^ 2 ≤ dist z (Vertical.focus p j) ^ 2 + p.extra z :=
  closure_minimal (s := p.solid A) (t := {z | Vertical.radius p j ^ 2 ≤ dist z (Vertical.focus p j) ^ 2 + p.extra z})
    (fun _ hw => (hw.2.2.1 j).le)
    (isClosed_le continuous_const (((continuous_id'.dist continuous_const).pow 2).add
      p.extra_continuous)) hz

private theorem weak_im (hz : z ∈ closure (p.solid A)) : |z.im| ≤ 4*p.ρ :=
  closure_minimal (s := p.solid A) (t := {z : ℂ | |z.im| ≤ 4*p.ρ}) (fun _ hw => hw.1.le)
    (isClosed_le Complex.continuous_im.abs continuous_const) hz

private theorem weak_apron (hz : z ∈ closure (p.solid A)) (hi : i ∉ A)
    (hx : 0 ≤ orient i z.re) :
    p.s ^ 2 ≤ dist z (-pole p.s) ^ 2 + p.extra z := by
  rcases hx.eq_or_lt with hx|hx
  · have he : z.re = 0 := by cases i <;> simpa [orient] using hx.symm
    have hd : p.capRadius ^ 2 ≤ dist z (-pole p.capRadius) ^ 2 + p.extra z := weak_disk hz false
    rw [p.extra_zero (by rw [he,abs_zero]; exact (half_pos p.size).le),add_zero,
      ← sub_nonneg,upper_sq,he] at hd
    have hy : z.im ≤ 0 := by
      by_contra! ht
      have hm : z.im-2*p.capRadius < 0 := by
        linarith only [(abs_le.mp (weak_im hz)).2,p.cap_large,p.size]
      linarith only [mul_neg_of_pos_of_neg ht hm,hd]
    linarith only [upper_sq z p.s,sq_nonneg z.re,sq_nonneg z.im,
      mul_nonpos_of_nonneg_of_nonpos (p.rad.trans_le p.upper).le hy,p.extra_nonneg z]
  have hu : p.solid A ⊆ {z : ℂ | orient i z.re ≤ 0} ∪
      {z : ℂ | p.s ^ 2 ≤ dist z (-pole p.s) ^ 2 + p.extra z} := by
    intro w hw
    rcases (hw.2.2.2 i).resolve_left hi with h|h
    · exact Or.inl h.le
    exact Or.inr h.le
  exact (closure_minimal hu ((isClosed_le (re_orient_continuous i) continuous_const).union
    (isClosed_le continuous_const (((continuous_id'.dist continuous_const).pow 2).add
      p.extra_continuous))) hz).resolve_left hx.not_ge

private theorem orient_move (p : Track) (s : ℝ) (z : ℂ) (i : Bool) :
    orient i (p.move s z).re = s * orient i z.re := by
  rw [p.move_re]
  cases i <;> simp [orient]

theorem move_solid {s : ℝ} (hs : 0 < s) (ht : s < 1) (hz : z ∈ closure (p.solid A)) :
    p.move s z ∈ p.solid A := by
  have hn : ‖z‖ ≤ 6*p.ρ :=
    closure_minimal (s := p.solid A) (t := {z : ℂ | ‖z‖ ≤ 6*p.ρ})
      (fun w hw => (Complex.norm_le_abs_re_add_abs_im w).trans
        (by linarith only [solid_x hw,hw.1]))
      (isClosed_le continuous_norm continuous_const) hz
  refine ⟨?_,fun i => ?_,fun j => p.move_fit hs ht hn (Vertical.radius_lower p j)
    (p.vertical_hub j) (weak_disk hz j),fun i => ?_⟩
  · have hy := abs_le.mp (weak_im hz)
    have hδ := mul_pos (sub_pos.mpr ht) p.size
    rw [p.move_im]
    exact abs_lt.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hy.1 hs.le,hδ],
      by linarith only [mul_le_mul_of_nonneg_left hy.2 hs.le,hδ]⟩
  · have hx : orient i z.re ≤ p.limWidth A i :=
      closure_minimal (s := p.solid A) (t := {z : ℂ | orient i z.re ≤ p.limWidth A i})
        (fun _ hw => (hw.2.1 i).le)
        (isClosed_le (re_orient_continuous i) continuous_const) hz
    rw [orient_move]
    exact (mul_le_mul_of_nonneg_left hx hs.le).trans_lt
      (mul_lt_of_lt_one_left ((half_pos p.size).trans_le (p.limWidth_bounds A i).1) ht)
  by_cases hi : i ∈ A
  · exact Or.inl hi
  rcases lt_or_ge (orient i z.re) 0 with hx|hx
  · exact Or.inr (Or.inl ((orient_move p s z i).trans_lt (mul_neg_of_pos_of_neg hs hx)))
  exact Or.inr (Or.inr (p.move_fit hs ht hn p.large_s p.apron_hub (weak_apron hz hi hx)))

theorem solid_inset (p : Track) (A : Set Bool) : Inset (p.solid A) p.hub := by
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s ht hs z hz
  exact move_solid hs ht hz

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
