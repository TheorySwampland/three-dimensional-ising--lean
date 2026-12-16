module

public import UniqueCFT.Entropy.Repair.Bent
public import UniqueCFT.Entropy.Repair.UpperDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two fixed conditions and the moving sites are disjoint after
the physical change of variables. The second patch can be retained
because the outer auxiliary radius is always at least two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Metric Sweep Sweep.Anchor Geometry.RepairArc
open BackPlace (Controls)
open Splice.Bent (inverse_left)

variable {g : Bend} {β b ρ N r : ℝ} {z : ℂ}

theorem time_at (g : Bend) (hn : 0 < N) (hz : z.im < 3) :
    time g N (N • bend z) = g.clock z := by
  rw [time,inv_smul_smul₀ hn.ne',inverse_left (divisor_ne hz)]

theorem patch_pivot (hz : z ∈ BackPlace.patch g) : g.pivot z ≤ g.T/8 := by
  have h := BackPlace.patch_box g hz
  rcases le_or_gt z.re 0 with hh|hh
  · have hs := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      hh g.cosine.le) g.sine.le
    rw [Bend.pivot]
    linarith only [hs,h.2.2.1,g.narrow,g.flat,g.radius]
  have hx := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp hz.1)
  exact g.pivot_small hh (by linarith only [le_abs_self z.re,hx,g.radius]) h.2.2.1.le

theorem patch_front (hz : z ∈ BackPlace.patch g) (ht : 7/4 ≤ r)
    (hr : r ∈ g.interval) : z ∈ g.front r :=
  (g.front_left ((patch_pivot hz).trans hr.1.le)).mpr
    (pole_mono (by norm_num) hz.2 ht)

theorem excludes (hz : z ∈ BackPlace.patch g) (hr : r ∈ g.interval) (h : 7/4 ≤ g.T-r) :
    g.rev z ∉ g.front r := by
  have he : g.pivot (g.rev z) ≠ r := ne_of_gt (by
    rw [Bend.pivot_rev]
    linarith only [patch_pivot hz,hr.2])
  rw [g.front_rev he,Layout.rev_rev]
  exact not_not.mpr (patch_front hz h (g.opposite hr))

theorem first_height (hz : z ∈ g.filled (1/1000)) : z.im < 3 := by
  rcases hz with h|h
  · exact h.1.2.2.2.trans (by norm_num)
  exact (pole_below h).2.2.trans (by norm_num)

theorem old_active_height (hz : z ∈ g.active) : z.im < 3 :=
  hz.1.2.2.trans (by norm_num)

theorem last_height (h : Controls g β b ρ)
    (hz : z ∈ g.flip (g.filled ρ ∪ BackPlace.patch g)) : z.im < 3 := by
  have hh : -1 < (g.rev z).im := by
    rcases hz with (ha|hd)|hp
    · linarith only [ha.1.2.2.1,h.depth,h.angle_small]
    · linarith only [(pole_below hd).2.1,h.reserve.2]
    linarith only [(BackPlace.patch_box g hp).2.2.1,h.depth,h.angle_small]
  change -1 < -g.Y-z.im at hh
  linarith only [hh,g.high]

theorem separate {U V : Set ℂ} (hu : ∀ {z}, z ∈ U → z.im < 3)
    (hv : ∀ {z}, z ∈ V → z.im < 3) (hd : Disjoint U V) :
    Disjoint (bend '' U) (bend '' V) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
  have hh : v = u := (inverse_left (divisor_ne (hv hv'))).symm.trans
    ((congrArg unbend he).trans (inverse_left (divisor_ne (hu hu'))))
  exact disjoint_left.mp hd hu' (hh ▸ hv')

theorem reserve (h : Controls g β b ρ) : g.Reserve (1/1000) :=
  ⟨by norm_num,by linarith only [h.range.1]⟩

theorem separated (h : Controls g β b ρ) :
    Disjoint (active g) (first g) ∧ Disjoint (active g) (last g ρ) ∧
      Disjoint (first g) (last g ρ) := by
  have ha {w : ℂ} (hw : w ∈ g.active \ g.flip (BackPlace.patch g)) :=
    old_active_height hw.1
  refine ⟨separate ha first_height ((reserve h).near.mono_left sdiff_subset),
    separate ha (last_height h) (disjoint_left.mpr ?_),
    separate first_height (last_height h) (disjoint_left.mpr ?_)⟩
  · intro w hw hx
    exact disjoint_left.mp h.reserve_disk.far hw.1 (hx.resolve_right hw.2)
  intro w hw hx
  have hi : g.filled ρ ⊆ g.filled (1/1000) :=
    union_subset_union (Subset.refl _) (fun _ hh => pole_mono h.pos hh h.reserve.2)
  rcases hx with hx|hx
  · exact disjoint_left.mp (reserve h).sides hw (hi hx)
  have ht : g.T/2 ∈ g.interval := ⟨by linarith only [g.total],by linarith only [g.total]⟩
  have he := excludes hx ht (by linarith only [h.range.1])
  rw [Layout.rev_rev] at he
  exact he ((reserve h).front ht hw)

end UniqueCFT.Entropy.Repair.Warp
end
