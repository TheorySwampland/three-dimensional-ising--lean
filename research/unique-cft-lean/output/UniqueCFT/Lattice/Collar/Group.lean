module

public import UniqueCFT.Lattice.Collar.Retain
public import UniqueCFT.Lattice.Loop.GuardCurve
import Mathlib.Tactic.Linarith

/-! Disjoint support neighborhoods yield two independent groups
for the contact decomposition. A single auxiliary radius serves both
groups. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric Narrow

variable {s r t η u ρ δ : ℝ} {z w : ℂ} {i j : Bool}
    (g : Size s r t η u ρ δ)

theorem piece_bound (hz : z ∈ g.piece r ρ i j) :
    dist z (anchor r t u ρ j) ≤ 4*ρ := by
  rw [← g.go_norm]
  have h : g.go r ρ j z ∈ tube ρ (-(3*ρ)) (3*ρ) := by
    cases i
    · exact tube_mono le_rfl (by linarith only [g.width_pos]) _ hz.1
    exact tube_mono (by linarith only [g.width_pos]) le_rfl _ hz.1
  obtain ⟨a,ha,he⟩ := (mem_tube_iff_exists (by linarith only [g.width_pos] :
    -(3*ρ) ≤ 3*ρ)).mp h
  have hh := norm_le_norm_sub_add (g.go r ρ j z) (a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  linarith only [hh,he,abs_le.mpr ha]

include g in
theorem far (hz : dist z (anchor r t u ρ true) ≤ 4*ρ)
    (hw : dist w (anchor r t u ρ false) ≤ 4*ρ) :
    δ/2 ≤ dist z w := by
  have h := dist_triangle (anchor r t u ρ false) w (anchor r t u ρ true)
  rw [dist_comm _ w] at h
  have he := dist_triangle w z (anchor r t u ρ true)
  rw [dist_comm w z] at he
  linarith only [hz,hw,h,he,g.anchor_separation,g.buffer_small,g.width_pos]

theorem disjoint_ends : Disjoint (g.plan.ends false) (g.plan.ends true) := by
  rw [g.ends_eq,g.ends_eq]
  have ha (j : Bool) : Disjoint (g.piece r ρ false j) (g.piece r ρ true j) :=
    (left_right_disjoint ρ (by linarith only [g.width_pos] : 0 ≤ 3*ρ)
      (by linarith only [g.width_pos] : 0 ≤ 3*ρ)).preimage (g.go r ρ j)
  apply disjoint_left.mpr
  rintro z (hx|hx) (hy|hy)
  · exact disjoint_left.mp (ha false) hx hy
  · exact (half_pos g.gap_pos).not_ge ((g.far (g.piece_bound hy) (g.piece_bound hx)).trans_eq
      (dist_self _))
  · exact (half_pos g.gap_pos).not_ge ((g.far (g.piece_bound hx) (g.piece_bound hy)).trans_eq
      (dist_self _))
  exact disjoint_left.mp (ha true) hx hy

theorem group_bound {k : ℕ} (hz : z ∈ g.plan.gate.group k) :
    dist z (anchor r t u ρ (side k)) ≤ 4*ρ := by
  rcases hz with (hl|hb)|hr
  · exact g.piece_bound (i := false) hl
  · exact (show dist z (anchor r t u ρ (side k)) < ρ from hb).le.trans
      (by linarith only [g.width_pos])
  exact g.piece_bound (i := true) hr

private theorem collect_zero {F : ℕ → Set ℂ} (hz : z ∈ collect F 0) : False := by
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp hz
  exact Nat.not_lt_zero _ ha

private theorem collect_one {F : ℕ → Set ℂ} (hz : z ∈ collect F 1) : z ∈ F 0 := by
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hz
  rwa [Nat.lt_one_iff.mp ha] at h

theorem separated (k : ℕ) (hk : k < g.plan.count) :
    g.plan.gate.separated (g.plan.gate.group k) (g.plan.gate.before k) := by
  left
  intro z hz _
  refine ⟨?_,?_⟩
  · have h := dist_triangle z (anchor r t u ρ (side k)) 0
    rw [dist_zero_right,dist_zero_right,g.norm_anchor] at h
    change ‖z‖ ≤ 2*r
    linarith only [h,g.group_bound hz,g.tiny,g.width_pos]
  intro w hw _
  change k < 2 at hk
  rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with he|he
  · subst k
    have ht : w ∈ g.plan.gate.group 0 := by
      rcases hw with (h|h)|h
      · exact .inl (.inl (collect_one h))
      · exact .inl (.inr (collect_one h))
      exact .inr (collect_one h)
    exact g.far (g.group_bound hz) (g.group_bound ht)
  rw [Nat.lt_one_iff.mp he] at hw
  rcases hw with (h|h)|h <;> exact (collect_zero h).elim

theorem valid : g.plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,g.deep,g.joint_base,fun _ hz => (g.joint_narrow hz).le,
    fun _ hz => g.on_axis hz,g.retained,g.retained_buffer,g.disjoint_ends,g.separated⟩
  · intro z hz
    change ‖z‖ + 2*(δ/2) ≤ 2*r
    linarith only [g.upper hz,g.tiny,g.width_pos,g.buffer_small]
  · intro z hz
    have hp : 0 < ‖z‖ := g.inner.trans ((inner_le _ _ _ _ _).trans_lt hz.2.1)
    exact g.positive (norm_pos_iff.mp hp) hz.2.2
  · intro z hz
    have hp : 0 < ‖z‖ := g.inner.trans ((inner_le _ _ _ _ _).trans_lt hz.2.1)
    exact g.negative (norm_pos_iff.mp hp) hz.2.2
  · exact disjoint_left.mpr fun _ hz hb => (openWing_subset false hz).2.1 hb
  · exact disjoint_left.mpr fun _ hz hb => (openWing_subset true hz).2.1 hb
  intro z hz
  have he : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  apply ball_base
  rw [mem_ball,dist_zero_right]
  linarith only [he,g.depth,g.gap_pos]

theorem seam : CurveCover g.plan.seam :=
  (CurveCover.sphere _ _).union (CurveCover.sphere _ _)

theorem bridge {allowed : ℝ → Prop} (ha : allowed ρ) :
    Bridge allowed (g.plan.gate.price 1) ∅ (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true) := by
  apply Bridge.split g.plan.gate g.valid.cuts g.valid.opens g.seam
  intro k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos ha (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

end UniqueCFT.Geometry.Collar.Band.Size
end
