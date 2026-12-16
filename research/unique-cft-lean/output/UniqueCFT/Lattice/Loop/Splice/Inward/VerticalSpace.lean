module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Trial
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalGrowth
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the concrete trial the complement of the filled chamber
is the active part of the room, up to omitted seams. The middle
segment of the vertical divider lies in the closed chamber. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Filter Curve
open scoped Topology

variable {p : Track} {q w k : ℝ} {z : ℂ} {U V : Set ℂ}

theorem support_outside (h : Vertical p p.core U V) (hu : U ⊆ p.flank false)
    (hv : V ⊆ p.flank true) (hq : 0 < q) (hz : z ∈ closure (h.line q hq).support) :
    z ∉ p.chamber := by
  apply closure_minimal _ p.chamber_open.isClosed_compl hz
  rintro y ((hy|hy)|hy)
  · exact p.flank_away false (hu hy)
  · exact p.flank_away true (hv hy)
  exact fun he => hy.1 (closure_mono (subset_union_right.trans subset_union_left)
    (p.chamber_seam.symm.closure_le p.chamber_open (subset_closure he)))

theorem chamber_outside (h : Vertical p p.core U V) (hw : 0 < w)
    (hr : z ∈ room p w) (hd : z ∉ closure p.chamber) :
    z ∈ interior (closure (h.line w hw).support) := by
  apply interior_maximal _ ((room_open p w).sdiff (isClosed_closure (s := p.chamber))) ⟨hr,hd⟩
  rintro y ⟨hy,hn⟩
  by_cases he : y ∈ closure (U ∪ p.core ∪ V)
  · rw [closure_union,closure_union] at he
    rcases he with (h|h)|h
    · exact closure_mono (subset_union_left.trans subset_union_left) h
    · exact (hn (closure_mono p.core_chamber h)).elim
    exact closure_mono (subset_union_right.trans subset_union_left) h
  exact subset_closure (.inr ⟨he,fun he' => he' hy⟩)

theorem moves_away (hk : 1 < k) (hz : z ∉ p.chamber) :
    dilation p k z ∉ closure p.chamber := by
  intro he
  have hp := zero_lt_one.trans hk
  have ht := p.chamber_shrink (k := k⁻¹) ⟨inv_pos.mpr hp,inv_lt_one_of_one_lt₀ hk⟩ _ he
  apply hz
  rwa [dilation,add_sub_cancel_right,inv_smul_smul₀ hp.ne',sub_add_cancel] at ht

theorem chamber_axis (hx : z.re = 0) (hl : -p.ρ ≤ z.im) (hu : z.im ≤ 0) :
    z ∈ closure p.chamber := by
  have ht : Tendsto (fun k : ℝ => dilation p k z) (𝓝[<] 1) (𝓝 z) := by
    have he : Continuous (fun k : ℝ => dilation p k z) := by unfold dilation; fun_prop
    simpa only [dilation,one_smul,sub_add_cancel] using (he.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk
  have hi := mul_lt_mul_of_pos_right hk.2 p.size
  refine p.axis_in_chamber (by rw [dilation_re,hx,mul_zero]) ?_ ?_
  · linarith only [dilation_im p k z,mul_le_mul_of_nonneg_left hl hk.1.le,hi]
  linarith only [dilation_im p k z,mul_nonpos_of_nonneg_of_nonpos hk.1.le hu,hi]

theorem room_axis (hq : 0 < q) (hx : z.re = 0) (hr : z ∈ room p q)
    (hd : z ∉ closure p.chamber) : z ∈ joint p q := by
  rcases hr with hc|hj
  · have hy := hc.2
    rw [hx,abs_zero,mul_zero,add_zero,max_eq_left (by linarith only [p.size,hq]),abs_lt] at hy
    rcases lt_or_ge 0 z.im with h|h
    · left
      rw [pad,mem_ball,← sq_lt_sq₀ dist_nonneg hq.le,center_sq]
      have hs : |rise p false z-q| < q :=
        abs_lt.mpr (by change -q < z.im-q ∧ z.im-q < q; constructor <;>
          linarith only [hy.2,h,hq])
      rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← sq_abs]
      exact pow_lt_pow_left₀ hs (abs_nonneg _) (by decide)
    have hn : z.im < -p.ρ := lt_of_not_ge fun hh => hd (chamber_axis hx hh h)
    right
    rw [pad,mem_ball,← sq_lt_sq₀ dist_nonneg hq.le,center_sq]
    have hs : |rise p true z-q| < q :=
      abs_lt.mpr (by change -q < -p.ρ-z.im-q ∧ -p.ρ-z.im-q < q; constructor <;>
        linarith only [hy.1,hn,hq])
    rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← sq_abs]
    exact pow_lt_pow_left₀ hs (abs_nonneg _) (by decide)
  exact hj

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
