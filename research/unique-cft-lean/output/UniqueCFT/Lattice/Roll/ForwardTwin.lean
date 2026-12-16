module

public import UniqueCFT.Lattice.Roll.ForwardRay
public import UniqueCFT.Geometry.Roll.ForwardBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Opening the central disk through two radial cuts. Removing a
strictly smaller disk except for the two terminal disks leaves all
points of either cut in a single narrow circular annulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

structure Twin (η ρ : ℝ) (U V : Set ℂ) : Prop where
  tilt : |η| ≤ 1/8
  pos : 0 < ρ
  tiny : ρ ≤ 1/2000000
  first : ∀ z ∈ U, 2*ρ ≤ bent η z ∧ ‖z‖ ≤ 16
  second : ∀ z ∈ V, bent η z ≤ -(2*ρ) ∧ ‖z‖ ≤ 16
  left : Disjoint U (ball 0 1)
  right : Disjoint V (ball 0 1)

namespace Twin

variable {η ρ : ℝ} {U V : Set ℂ} {i o : Bool} {z w : ℂ} (p : Twin η ρ U V)

def ray (k : ℕ) := decide (1 ≤ k)

def joint (η ρ : ℝ) := port η ρ false ∪ port η ρ true

def hole (η ρ : ℝ) := ball (0:ℂ) (1-ρ/2) \ joint η ρ

def seam (η ρ : ℝ) := portSeam (angle η false) 1 ρ ∪ portSeam (angle η true) 1 ρ

include p

theorem small : ρ ≤ 1/32 := by linarith only [p.tiny]
theorem tiny_gap : 32*(ρ^2/200) ≤ ρ := cut_price_small p.pos (by linarith only [p.tiny])

def rail : LineCut where
  B := ball 0 1
  U := U
  V := V
  hole := hole η ρ
  x := bent η
  count := 2
  base k := port η ρ (ray k)
  piece i k := halfPort η ρ (ray k) i
  seam := seam η ρ
  ρ := ρ
  δ := ρ^2/200
  R := 20
  positive := div_pos (sq_pos_of_pos p.pos) (by norm_num)
  radius := by norm_num
  small := p.tiny_gap
  lip := bent_dist p.tilt

theorem in_joint (hz : z ∈ port η ρ o) : z ∈ p.rail.joint := by
  cases o
  · exact mem_iUnion₂.mpr ⟨0,by change 0 < 2; decide,hz⟩
  exact mem_iUnion₂.mpr ⟨1,by change 1 < 2; decide,hz⟩

theorem in_ends (hz : z ∈ halfPort η ρ o i) : z ∈ p.rail.ends i := by
  cases o
  · exact mem_iUnion₂.mpr ⟨0,by change 0 < 2; decide,hz⟩
  exact mem_iUnion₂.mpr ⟨1,by change 1 < 2; decide,hz⟩

theorem joint_eq : p.rail.joint = joint η ρ := by
  refine Subset.antisymm ?_ (union_subset (fun _ h => p.in_joint h) (fun _ h => p.in_joint h))
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hz
  change z ∈ port η ρ (ray k) at hk
  cases he : ray k
  · exact Or.inl (he ▸ hk)
  exact Or.inr (he ▸ hk)

theorem middle : p.rail.joint ⊆ p.rail.B \ p.rail.hole := by
  rw [p.joint_eq]
  intro z hz
  exact ⟨hz.elim (port_inside ⟨p.pos,p.small⟩) (port_inside ⟨p.pos,p.small⟩),fun h => h.2 hz⟩

theorem width (hz : z ∈ p.rail.joint) : |bent η z| ≤ ρ := by
  obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hz
  change z ∈ port η ρ (ray k) at hk
  obtain ⟨hh,hn⟩ := port_bound p.small hk
  rw [bent_eq p.tilt (show 0 ≤ up (ray k) z by linarith only [high_up p.tilt hh hn])]
  exact (outerBase_bound hk).1.le

theorem side_ends (hz : z ∈ p.rail.ends i) : 0 < orient i (bent η z) := by
  obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hz
  change z ∈ halfPort η ρ (ray k) i at hk
  obtain ⟨hh,hn⟩ := halfPort_bound p.small hk
  rw [bent_eq p.tilt (show 0 ≤ up (ray k) z by linarith only [high_up p.tilt hh hn])]
  exact hk.1

theorem apart : Disjoint (p.rail.ends false) (p.rail.ends true) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  have h₁ : 0 < bent η z := p.side_ends hz
  have h₂ : 0 < -bent η z := p.side_ends hw
  exact h₂.not_ge (neg_nonpos.mpr h₁.le)

theorem first_ball (hz : z ∈ p.rail.support) : ‖z‖ + 2*p.rail.δ ≤ p.rail.R := by
  change ‖z‖ + 2*(ρ^2/200) ≤ 20
  rcases hz with (hz|hz)|hz
  · linarith only [(p.first _ hz).2,p.tiny_gap,p.small]
  · linarith only [(p.second _ hz).2,p.tiny_gap,p.small]
  have he : z ∈ ball (0:ℂ) 1 := hz.1
  linarith only [mem_ball_zero_iff.mp he,p.tiny_gap,p.small]

theorem inside (hz : z ∈ p.rail.hole) : z ∈ ball (0:ℂ) 1 :=
  ball_subset_ball (by linarith only [p.pos] : 1-ρ/2 ≤ 1) hz.1

theorem deep : p.rail.gate.separated p.rail.hole (p.rail.U ∪ p.rail.B)ᶜ := by
  left
  intro z hz _
  have ha := mem_ball_zero_iff.mp (p.inside hz)
  refine ⟨by change ‖z‖ ≤ 20; linarith only [ha],?_⟩
  intro w hw _
  have hb : 1 ≤ ‖w‖ := le_of_not_gt fun he => hw (Or.inr (mem_ball_zero_iff.mpr he))
  have hc : ‖z‖ < 1-ρ/2 := mem_ball_zero_iff.mp hz.1
  have hd := dist_triangle w z 0
  rw [dist_comm w z,dist_zero_right,dist_zero_right] at hd
  change ρ^2/200 ≤ dist z w
  linarith only [hb,hc,hd,p.tiny_gap,p.pos]

theorem axis (hz : z ∈ p.rail.B \ p.rail.hole) (he : p.rail.x z = 0) :
    z ∈ p.rail.joint ∪ p.rail.seam := by
  right
  obtain ⟨o,ho⟩ := up_choice z
  have hh : side (angle η o) z = 0 := (bent_eq p.tilt ho).symm.trans he
  have hl : ‖z‖ ≤ 20 := by
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    linarith only [hn]
  have hw : z ∈ portSeam (angle η o) 1 ρ := Or.inl (Or.inl ⟨hh,hl⟩)
  cases o
  · exact Or.inl hw
  exact Or.inr hw

theorem group_bound {k : ℕ} (hz : z ∈ p.rail.gate.group k) :
    1/2 < up (ray k) z ∧ ‖z‖ ≤ 2 := by
  have h : 7/8 < high η (ray k) z ∧ ‖z‖ ≤ 2 :=
    hz.elim (fun h => h.elim (fun h => halfPort_bound p.small h) (fun h => port_bound p.small h))
      (fun h => halfPort_bound p.small h)
  exact ⟨high_up p.tilt h.1 h.2,h.2⟩

theorem groups (k : ℕ) (hk : k < p.rail.count) :
    p.rail.gate.separated (p.rail.gate.group k) (p.rail.gate.before k) := by
  left
  intro z hz _
  obtain ⟨h₁,hz⟩ := p.group_bound hz
  refine ⟨by change ‖z‖ ≤ 20; linarith only [hz],?_⟩
  intro w hw _
  have he : ∃ j < k, w ∈ p.rail.gate.group j := by
    rcases hw with (ha|ha)|ha <;> obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp ha
    · exact ⟨j,hj,Or.inl (Or.inl hu)⟩
    · exact ⟨j,hj,Or.inl (Or.inr hu)⟩
    exact ⟨j,hj,Or.inr hu⟩
  obtain ⟨j,hj,hw'⟩ := he
  change k < 2 at hk
  have h₂ := (p.group_bound hw').1
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 1 := by omega
  change 1/2 < -z.im at h₁
  change 1/2 < w.im at h₂
  have hm := (le_abs_self _).trans (Complex.abs_im_le_norm (w-z))
  rw [Complex.sub_im,← dist_eq_norm,dist_comm] at hm
  change ρ^2/200 ≤ dist z w
  linarith only [p.tiny_gap,p.small,h₁,h₂,hm]

end Twin
end UniqueCFT.Geometry.Roll
end
