module

public import UniqueCFT.Entropy.Repair.Join.Arc
public import UniqueCFT.Geometry.ArcBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! A half-arc at any angular offset carries the normal recorded in
the actual four-piece normal graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Set Real

def OnArc (N R r a : ℝ) (p : Plane) (θ s δ x : ℝ) : Prop :=
  |θ + δ*sign s*x| ≤ 1/4 ∧
  (N • position p θ s δ x,normal (θ+δ*sign s*x)) ∈ contacts (N*R) (N*r) a

def Track (h : Half) : Prop :=
  ∀ {G N R r a x}, Patch G (N*R) (N*r) a → 0 < N → Ordered a → x ∈ Icc 0 (h.length a) →
    OnArc N R r a (h.vertex R r a) (angle (h.start a)) (h.signed R r) h.dir x

variable {G : CapGraph} {N R r a x s θ : ℝ} {p u v : Plane}

private theorem visit (h : SignedArc G N p u v s a)
    (hc : contactArc (N • p) u v (N*s) ⊆ contacts (N*R) (N*r) a)
    (hθ : θ ∈ uIcc (angle u) (angle v)) :
    |θ| ≤ 1/4 ∧ (circleArc (N • p) u (N*s) θ,normal θ) ∈ contacts (N*R) (N*r) a := by
  have ha : |θ| ≤ 1/4 := by
    rw [abs_le]
    exact uIcc_subset_Icc (abs_le.mp h.first) (abs_le.mp h.last) hθ
  refine ⟨ha,hc ⟨?_,Up.of_angle (ha.trans (by norm_num)),rfl⟩⟩
  have hv : Continuous (arcAngle u v) := by unfold arcAngle; fun_prop
  have ht : θ ∈ uIcc (arcAngle u v 0) (arcAngle u v 1) := by simpa [arcAngle] using hθ
  obtain ⟨y,hy,he⟩ := intermediate_value_uIcc hv.continuousOn ht
  rw [uIcc_of_le zero_le_one] at hy
  exact ⟨y,hy,by rw [arcPath,he]⟩

private theorem range_angles (h : SignedArc G N p u v s a) (hn : 0 < N)
    (hx : x ∈ Icc 0 (opening u v)) :
    angle u + 1*sign s*x ∈ uIcc (angle u) (angle v) ∧
    angle v + -1*sign s*x ∈ uIcc (angle u) (angle v) := by
  have hd : 0 < s * (angle v-angle u) :=
    pos_of_mul_pos_right (by rw [← mul_assoc]; exact h.trace.direction) hn.le
  unfold opening at hx
  rcases mul_pos_iff.mp hd with ⟨hs,ha⟩|⟨hs,ha⟩
  · rw [abs_of_pos ha] at hx
    rw [sign_of_pos hs,uIcc_of_le (sub_pos.mp ha).le]
    constructor <;> constructor <;> linarith only [hx.1,hx.2]
  rw [abs_of_neg ha] at hx
  rw [sign_of_neg hs,uIcc_of_ge (sub_neg.mp ha).le]
  constructor <;> constructor <;> linarith only [hx.1,hx.2]

theorem head_track (h : SignedArc G N p u v s a) (hn : 0 < N)
    (hc : contactArc (N • p) u v (N*s) ⊆ contacts (N*R) (N*r) a)
    (hx : x ∈ Icc 0 (opening u v)) : OnArc N R r a p (angle u) s 1 x := by
  rw [OnArc,position,h.trace.start,circleArc,← scale_end]
  exact visit h hc (range_angles h hn hx).1

theorem tail_track (h : SignedArc G N p u v s a) (hn : 0 < N)
    (hc : contactArc (N • p) u v (N*s) ⊆ contacts (N*R) (N*r) a)
    (hx : x ∈ Icc 0 (opening v u)) : OnArc N R r a (arcEnd p u v s) (angle v) s (-1) x := by
  rw [show opening v u = opening u v by rw [opening,opening,abs_sub_comm]] at hx
  rw [OnArc,position,h.trace.finish,reanchor,circleArc,← scale_end]
  exact visit h hc (range_angles h hn hx).2

private theorem contact₀ (N R r a : ℝ) :
    contactArc (N • p₀ R r a) (n₀ a) (n₁ a) (N*r) ⊆ contacts (N*R) (N*r) a := by
  rw [← scale_p₀]
  exact fun _ hz => .inl (.inl (.inl hz))

theorem arc₀_track : Track arc₀ :=
  fun hp hn ho hx => head_track (signed₀ hp ho) hn (contact₀ _ _ _ _) hx

theorem back₀_track : Track back₀ :=
  fun hp hn ho hx => tail_track (signed₀ hp ho) hn (contact₀ _ _ _ _) hx

private theorem contact₁ (N R r a : ℝ) :
    contactArc (N • p₁ R r a) (n₁ a) (n₂ a) (N*(-R)) ⊆ contacts (N*R) (N*r) a := by
  rw [← scale_p₁,mul_neg]
  exact fun _ hz => .inl (.inl (.inr hz))

theorem arc₁_track : Track arc₁ :=
  fun hp hn ho hx => head_track (signed₁ hp ho) hn (contact₁ _ _ _ _) hx

theorem back₁_track : Track back₁ :=
  fun hp hn ho hx => tail_track (signed₁ hp ho) hn (contact₁ _ _ _ _) hx

private theorem contact₂ (N R r a : ℝ) :
    contactArc (N • p₂ R r a) (n₂ a) (n₃ a) (N*r) ⊆ contacts (N*R) (N*r) a := by
  rw [← scale_p₂]
  exact fun _ hz => .inl (.inr hz)

theorem arc₂_track : Track arc₂ :=
  fun hp hn ho hx => head_track (signed₂ hp ho) hn (contact₂ _ _ _ _) hx

theorem back₂_track : Track back₂ :=
  fun hp hn ho hx => tail_track (signed₂ hp ho) hn (contact₂ _ _ _ _) hx

private theorem contact₃ (N R r a : ℝ) :
    contactArc (N • p₃ R r a) (n₃ a) (n₄ a) (N*(-R)) ⊆ contacts (N*R) (N*r) a := by
  rw [← scale_p₃,mul_neg]
  exact fun _ hz => .inr hz

theorem arc₃_track : Track arc₃ :=
  fun hp hn ho hx => head_track (signed₃ hp ho) hn (contact₃ _ _ _ _) hx

theorem back₃_track : Track back₃ :=
  fun hp hn ho hx => tail_track (signed₃ hp ho) hn (contact₃ _ _ _ _) hx

end UniqueCFT.Entropy.Repair.Join.Half
end
