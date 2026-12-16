module

public import UniqueCFT.Entropy.Repair.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact matching on the two short plates and the tangent disks.
The signed pair shares its contact frame after reversal of one side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Real Set Metric Sweep.Anchor

def anchored (g : Bend) (A : Set ℂ) (N : ℝ) (p : Plane) (θ s δ : ℝ) :=
  g.localAt (N*|s|) ⁻¹' localSide A N p θ s δ

structure Ready (g : Bend) (G : CapGraph) (N : ℝ) (p : Plane) (θ s δ β : ℝ) : Prop
    extends Branch G N p θ s δ β where
  inside : ball (pole (g.T/128)) (g.T/128) ⊆ anchored g G.body N p θ s δ

variable {G : CapGraph} {g : Bend} {s t N θ δ β : ℝ} {p u : Plane} {z : ℂ}

theorem Branch.ready (hb : Branch G N p (Geometry.angle u) s δ β) (hu : normal (Geometry.angle u) = u)
    (hs : Supports G.body (N • p) u (N*s)) (hi : N*|s| ∈ g.interval) :
    Ready g G N p (Geometry.angle u) s δ β := by
  refine ⟨hb,fun z hz => ?_⟩
  apply branch_support hb.scale hb.signed hb.direction hu hs
  rw [mem_ball,g.local_dist]
  exact pole_mono (by linarith only [g.total]) hz (by linarith only [hi.1,g.total])

theorem anchored_rev (h : g.T = N*|s| + N*|t|) (hp : 0 < s ∧ t < 0 ∨ s < 0 ∧ 0 < t)
    (A : Set ℂ) (p : Plane) (θ δ : ℝ) (z : ℂ) :
    z ∈ anchored g A N p θ s δ ↔ g.rev z ∉ anchored g A N p θ t (-δ) := by
  have ht : N*|t| = g.T-N*|s| := by linarith only [h]
  have he (w : ℂ) : frame N p θ t (-δ) (-w) = frame N p θ s δ w := by
    have hh : face t (-δ) (-w) = face s δ w := by
      rcases hp with ⟨hs,ht'⟩|⟨hs,ht'⟩ <;>
        apply Complex.ext <;> simp [face,sign_of_pos,sign_of_neg,hs,ht']
    rw [frame,frame,hh]
  rw [anchored,anchored,mem_preimage,mem_preimage,ht,g.local_rev,
    localSide,localSide,mem_preimage,mem_preimage,he]
  rcases hp with ⟨hs,ht'⟩|⟨hs,ht'⟩
  · simp only [side,ite_eq_left hs,ite_eq_right ht'.not_gt,mem_compl_iff,not_not]
  simp only [side,ite_eq_left ht',ite_eq_right hs.not_gt,mem_compl_iff]

private theorem left_common (hb : Branch G N p θ s δ β) (hg : g.Opening β)
    (hd : g.T ≤ 2*G.T) (hi : N*|s| ∈ g.interval) (hz : z ∈ g.zone)
    (hx : g.pivot z < N*|s|) (hr : dist z (pole (N*|s|)) ≠ N*|s|) :
    z ∈ anchored g G.body N p θ s δ ↔ z ∈ g.front (N*|s|) := by
  have hu : ‖g.localAt (N*|s|) z‖ ≤ G.T/8 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hm := mul_le_mul_of_nonneg_left hg.small g.total.le
    have hl := mul_le_mul_of_nonneg_left (sin_le hg.positive.le) (g.positive hi).le
    have hr := mul_le_mul_of_nonneg_left (sin_le hg.positive.le) (g.positive (g.opposite hi)).le
    have ht : |(g.localAt (N*|s|) z).re| ≤ g.T*β := by
      rw [abs_le]
      constructor
      · linarith only [hg.left_limit hi hz,hl,mul_pos (g.positive (g.opposite hi)) hg.positive]
      linarith only [hg.right_limit hi hz,hr,mul_pos (g.positive hi) hg.positive]
    linarith only [g.local_height hz hi,ht,hd,hg.gap,hm,g.total]
  have hl := (abs_lt.mp (g.local_touch hz hi)).1
  have hv : (g.localAt (N*|s|) z).re < 0 := by
    rw [g.local_pivot]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) g.sine
  rw [anchored,mem_preimage,hb.mem hg.range hv.le (hg.left_limit hi hz).le hl hu
    (.inr (by rw [g.local_dist]; exact hr)),g.local_dist,g.front_left hx.le]

theorem Ready.trap (h : Ready g G N p θ s δ β) (k : Ready g G N p θ t (-δ) β)
    (hg : g.Opening β) (hd : g.T ≤ 2*G.T) (hi : N*|s| ∈ g.interval)
    (he : g.T = N*|s| + N*|t|) (hp : 0 < s ∧ t < 0 ∨ s < 0 ∧ 0 < t) :
    g.Trap (g.T/128) (N*|s|) (anchored g G.body N p θ s δ) := by
  have ht : g.T-N*|s| = N*|t| := by linarith only [he]
  refine ⟨⟨(measurable_side G.measurable_body _ _ _ _ _).preimage (g.measurable_localAt _),?_⟩,
    h.inside,fun z hz hv => (anchored_rev he hp _ _ _ _ z).mp hv (k.inside hz)⟩
  intro z hz hr
  rcases hr.1.lt_or_gt with hx|hx
  · exact left_common h.toBranch hg hd hi hz hx hr.2.1
  have hi' := g.opposite hi
  have hn := hr.2.2
  rw [ht] at hi' hn
  have hv : g.pivot (g.rev z) < N*|t| := by
    rw [g.pivot_rev]
    linarith only [ht,hx]
  rw [anchored_rev he hp,g.front_rev hr.1,ht,
    left_common k.toBranch hg hd hi' (g.zone_rev hz) hv hn]

theorem Ready.traps (h : Ready g G N p θ s δ β) (k : Ready g G N p θ t (-δ) β)
    (hg : g.Opening β) (hd : g.T ≤ 2*G.T) (hi : N*|s| ∈ g.interval)
    (he : g.T = N*|s| + N*|t|) (hs : 0 < s) (ht : t < 0) :
    g.Trap (g.T/128) (N*|s|) (anchored g G.body N p θ s δ) ∧
    g.Trap (g.T/128) (N*|t|) (anchored g G.body N p θ t (-δ)) := by
  have hi' := g.opposite hi
  rw [show g.T-N*|s| = N*|t| by linarith only [he]] at hi'
  exact ⟨h.trap k hg hd hi he (.inl ⟨hs,ht⟩),k.trap (by rwa [neg_neg]) hg hd hi'
    (he.trans (add_comm _ _)) (.inr ⟨ht,hs⟩)⟩

end UniqueCFT.Entropy.Repair
end
