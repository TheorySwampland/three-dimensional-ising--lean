module

public import UniqueCFT.Entropy.Splice.Band
public import UniqueCFT.Lattice.Loop.ContactGate
public import UniqueCFT.Lattice.Curve.Regular
import Mathlib.Tactic.Linarith

/-! A two-station cut on the original support disk with the
unchanged exterior wings. The removed middle has a fixed positive
distance from the outside of the disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Anchor Curve Geometry.Collar.Chart

def branch (k : ℕ) : Bool := decide (1 ≤ k)
def hole (r ρ : ℝ) := closedBall (0:ℂ) (r-ρ) \ pair r ρ

theorem collect_pair (F : Bool → Set ℂ) :
    collect (fun k => F (branch k)) 2 = F false ∪ F true := by
  ext z
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,_,h⟩
    cases he : branch k
    · exact .inl (he ▸ h)
    exact .inr (he ▸ h)
  rintro (h|h)
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,h⟩

variable {g : Bend} {r b L ρ δ : ℝ} {z : ℂ} {i j : Bool}

theorem pad_pair (hz : z ∈ pad r ρ j) : z ∈ pair r ρ := by
  cases j
  · exact Or.inl hz
  exact Or.inr hz

theorem on_seam (hz : dist z (station r ρ j) = ρ) : z ∈ seam r ρ := by
  cases j
  · exact Or.inl hz
  exact Or.inr hz

namespace Aperture
variable (h : Aperture g r b L ρ δ)

def plan : LineCut where
  B := ball 0 r
  U := head g r b
  V := tail g r b L
  hole := hole r ρ
  x := line r
  count := 2
  base k := pad r ρ (branch k)
  piece i k := arm r ρ i (branch k)
  seam := seam r ρ
  ρ := ρ
  δ := δ
  R := L+2*δ
  positive := h.positive
  radius := by linarith only [h.outer,h.reserve.pos,h.positive]
  small := h.thin
  lip := line_lip _

theorem joint_eq : h.plan.joint = pair r ρ := collect_pair (pad r ρ)
theorem ends_eq (i : Bool) : h.plan.ends i = arm r ρ i false ∪ arm r ρ i true :=
  collect_pair (arm r ρ i)

theorem ends_mem (hz : z ∈ arm r ρ i j) : z ∈ h.plan.ends i := by
  rw [h.ends_eq]
  cases j
  · exact Or.inl hz
  exact Or.inr hz

theorem member (hz : z ∈ h.plan.support) : z ∈ support g r b L :=
  hz.imp_right (fun ht => ht.1)

theorem support_bound (hz : z ∈ h.plan.support) : ‖z‖ + 2*h.plan.δ ≤ h.plan.R := by
  change ‖z‖ + 2*δ ≤ L+2*δ
  apply add_le_add_left
  rcases h.member hz with (hu|hv)|hb
  · linarith only [h.head_norm hu,h.outer,h.reserve.pos]
  · exact hv.1.2.2.2.le
  rw [mem_ball,dist_zero_right] at hb
  linarith only [hb,h.outer,h.reserve.pos]

theorem support_lower (hz : z ∈ h.plan.support) (hj : z ∉ h.plan.joint) :
    r-ρ < ‖z‖ := by
  rcases hz with hz|hz
  · have hh : 0 < height r z := hz.elim (fun hv => hv.1.1) (fun hw => hw.1.1)
    rw [height_norm,sub_pos,sq_lt_sq₀ h.reserve.pos.le (norm_nonneg _)] at hh
    linarith only [hh,h.radius]
  rw [h.joint_eq] at hj
  exact lt_of_not_ge fun ht => hz.2 ⟨by rwa [mem_closedBall,dist_zero_right],hj⟩

theorem hole_inside : h.plan.hole ⊆ h.plan.B := by
  intro z hz
  have hm : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  change dist z 0 < r
  rw [dist_zero_right]
  linarith only [hm,h.radius]

theorem hole_deep : h.plan.gate.separated h.plan.hole (h.plan.U ∪ h.plan.B)ᶜ := by
  left
  intro z hz _
  have hm : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  change ‖z‖ ≤ L+2*δ ∧ _
  refine ⟨by linarith only [hm,h.outer,h.reserve.pos,h.radius,h.positive],?_⟩
  intro w hw _
  have hn : r ≤ dist w 0 := le_of_not_gt fun h₀ => hw (Or.inr h₀)
  have ht := dist_triangle w z 0
  rw [dist_comm w z,dist_zero_right (a := z)] at ht
  change δ ≤ dist z w
  linarith only [hn,ht,hm,h.thin,h.positive]

theorem middle : h.plan.joint ⊆ h.plan.B \ h.plan.hole := by
  rw [h.joint_eq]
  intro z hz
  exact ⟨hz.elim h.pad_ball h.pad_ball,fun hh => hh.2 hz⟩

theorem narrow (hz : z ∈ h.plan.joint) : |line r z| < ρ := by
  rw [h.joint_eq] at hz
  exact hz.elim h.pad_line h.pad_line

end Aperture
end UniqueCFT.Entropy.Sweep.Splice
end
