module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Location
import Mathlib.Tactic.Linarith

/-! The two groups are separated before any auxiliary radius is
chosen for the inner cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z w : ℂ} {i : Bool}

theorem group_zero (hz : z ∈ p.plan.gate.group 0) : ‖z‖ ≤ 6*p.ρ := by
  rcases hz with (hu|hb)|hv
  · exact p.flank_bound false hu
  · have hh : z ∈ p.core := hb
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
      linarith only [hh.2.1,hh.2.2.1,p.size])
  exact p.flank_bound true hv

theorem group_one (hz : z ∈ p.plan.gate.group 1) : dist z p.anchor ≤ 4*p.ρ := by
  rcases hz with (hu|hb)|hv
  · exact p.finger_bound (i := false) hu
  · have hh : ‖p.localFrame z‖ < p.ρ := by
      change p.localFrame z ∈ ball 0 p.ρ at hb
      rwa [mem_ball,dist_zero_right] at hb
    rw [p.center_norm] at hh
    linarith only [hh,p.size]
  exact p.finger_bound (i := true) hv

theorem apart_groups (hz : z ∈ p.plan.gate.group 1) (hw : w ∈ p.plan.gate.group 0) :
    p.δ ≤ dist z w := by
  have hx : p.anchor.re - z.re ≤ dist z p.anchor := by
    rw [dist_comm]
    exact (le_abs_self _).trans (cross_lip false _ _)
  have hy : z.re-w.re ≤ dist z w := (le_abs_self _).trans (cross_lip false _ _)
  have hw' := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  linarith only [hx,hy,hw',p.center_re,p.group_one hz,p.group_zero hw,p.inside,p.thin,p.gap]

theorem ends : Disjoint (p.plan.ends false) (p.plan.ends true) := by
  rw [p.ends_eq,p.ends_eq]
  apply disjoint_left.mpr
  rintro z (hx|hx) (hy|hy)
  · exact (show 0 < z.re from hx.2.1).not_ge (neg_pos.mp hy.2.1).le
  · exact p.gap.not_ge ((p.apart_groups (z := z) (w := z)
      (.inr hy) (.inl (.inl hx))).trans_eq (dist_self z))
  · exact p.gap.not_ge ((p.apart_groups (z := z) (w := z)
      (.inl (.inl hx)) (.inr hy)).trans_eq (dist_self z))
  have hu : 0 ≤ 3*p.ρ := by linarith only [p.size]
  exact disjoint_left.mp ((left_right_disjoint p.ρ hu hu).preimage p.localFrame) hx hy

theorem groups (k : ℕ) (hk : k < p.plan.count) :
    p.plan.gate.separated (p.plan.gate.group k) (p.plan.gate.before k) := by
  change k < 2 at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · right
    intro z hz _
    simp [Gate.before,collect] at hz
  left
  intro z hz _
  refine ⟨?_,?_⟩
  · have h₁ := (norm_le_norm_sub_add z p.anchor)
    rw [← dist_eq_norm] at h₁
    have h₂ := Complex.norm_le_abs_re_add_abs_im p.anchor
    rw [abs_of_pos (p.length.trans_le p.center_re)] at h₂
    have h₃ : p.anchor.re ≤ p.r := by
      change p.u*(p.r-p.ρ) ≤ p.r
      exact (mul_le_of_le_one_left (by linarith only [p.room,p.size])
        (by linarith only [p.u_le,p.small] : p.u ≤ 1)).trans (sub_le_self _ p.size.le)
    change ‖z‖ ≤ p.L + 4*p.r
    linarith only [h₁,h₂,h₃,p.group_one hz,p.outer,p.center_im,p.width,p.room,p.size]
  intro w hw _
  have he (U : ℕ → Set ℂ) : collect U 1 = U 0 := by ext; simp [collect]
  rw [Gate.before,he,he,he] at hw
  exact p.apart_groups hz hw

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
