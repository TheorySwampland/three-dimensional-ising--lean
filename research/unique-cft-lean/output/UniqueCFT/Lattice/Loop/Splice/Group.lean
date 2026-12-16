module

public import UniqueCFT.Lattice.Loop.Splice.Retained
import Mathlib.Tactic.Linarith

/-! Each local group fits inside a ball of four times the auxiliary
radius. The disks are centered on perpendicular radii of the fixed
support disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Aperture

open Set Metric Anchor Curve

variable {g : Bend} {r b L ρ δ : ℝ} {z w : ℂ} {i j : Bool}
    (h : Aperture g r b L ρ δ)
include h

theorem arm_bound (hz : z ∈ arm r ρ i j) : dist z (station r ρ j) ≤ 4*ρ := by
  rw [← go_norm]
  have he : go r ρ j z ∈ tube ρ (-(3*ρ)) (3*ρ) := by
    cases i
    · exact tube_mono le_rfl (by linarith only [h.radius]) _ hz.1
    exact tube_mono (by linarith only [h.radius]) le_rfl _ hz.1
  obtain ⟨a,ha,ht⟩ := (mem_tube_iff_exists
    (show -(3*ρ) ≤ 3*ρ by linarith only [h.radius])).mp he
  have hl := norm_le_norm_sub_add (go r ρ j z) (a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hl
  linarith only [hl,ht,abs_le.mpr ha]

theorem distance (hz : dist z (station r ρ true) ≤ 4*ρ)
    (hw : dist w (station r ρ false) ≤ 4*ρ) : δ ≤ dist z w := by
  have hi := (le_abs_self _).trans (cross_lip false (station r ρ true) (station r ρ false))
  change r-ρ-0 ≤ _ at hi
  have ht := dist_triangle (station r ρ true) z (station r ρ false)
  rw [dist_comm _ z] at ht
  linarith only [hz,hw,hi,ht,dist_triangle z w (station r ρ false),h.span,h.thin,h.positive]

theorem ends : Disjoint (h.plan.ends false) (h.plan.ends true) := by
  rw [h.ends_eq,h.ends_eq]
  have ha (j : Bool) : Disjoint (arm r ρ false j) (arm r ρ true j) :=
    (left_right_disjoint ρ (by linarith only [h.radius] : 0 ≤ 3*ρ)
      (by linarith only [h.radius] : 0 ≤ 3*ρ)).preimage (go r ρ j)
  apply disjoint_left.mpr
  rintro z (hx|hx) (hy|hy)
  · exact disjoint_left.mp (ha false) hx hy
  · exact h.positive.not_ge ((h.distance (h.arm_bound hy) (h.arm_bound hx)).trans_eq (dist_self _))
  · exact h.positive.not_ge ((h.distance (h.arm_bound hx) (h.arm_bound hy)).trans_eq (dist_self _))
  exact disjoint_left.mp (ha true) hx hy

theorem group_bound {k : ℕ} (hz : z ∈ h.plan.gate.group k) :
    dist z (station r ρ (branch k)) ≤ 4*ρ := by
  rcases hz with (hu|hb)|hv
  · exact h.arm_bound (i := false) hu
  · exact (show dist z (station r ρ (branch k)) < ρ from hb).le.trans
      (by linarith only [h.radius])
  exact h.arm_bound (i := true) hv

theorem separated (k : ℕ) (hk : k < h.plan.count) :
    h.plan.gate.separated (h.plan.gate.group k) (h.plan.gate.before k) := by
  left
  intro z hz _
  refine ⟨?_,?_⟩
  · have ht := dist_triangle z (station r ρ (branch k)) 0
    rw [dist_zero_right,dist_zero_right,h.station_norm] at ht
    change ‖z‖ ≤ L+2*δ
    linarith only [ht,h.group_bound hz,h.span,h.outer,h.radius,h.positive]
  intro w hw _
  have hw' : ∃ n < k, w ∈ h.plan.gate.group n := by
    rcases hw with (hx|hx)|hx
    · obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp hx
      exact ⟨n,hn,.inl (.inl he)⟩
    · obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp hx
      exact ⟨n,hn,.inl (.inr he)⟩
    obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp hx
    exact ⟨n,hn,.inr he⟩
  obtain ⟨n,hn,he⟩ := hw'
  change k < 2 at hk
  obtain rfl : k = 1 := by omega
  obtain rfl : n = 0 := by omega
  exact h.distance (h.group_bound hz) (h.group_bound he)

theorem valid : h.plan.Valid := by
  have hw := compact_windows g h.reserve.pos b L
  exact ⟨fun _ hz => h.support_bound hz,fun _ hz => h.inlet hz,fun _ hz => h.outlet hz,
    hw.base_right.symm,hw.base_left.symm,h.hole_inside,h.hole_deep,h.middle,
    fun _ hz => (h.narrow hz).le,fun _ hz => h.on_axis hz,h.retained,h.buffer,h.ends,h.separated⟩

end UniqueCFT.Entropy.Sweep.Splice.Aperture
end
