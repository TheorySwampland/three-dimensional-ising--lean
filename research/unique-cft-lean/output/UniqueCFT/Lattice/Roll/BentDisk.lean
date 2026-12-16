module

public import UniqueCFT.Lattice.Roll.ForwardWindow
public import UniqueCFT.Geometry.Collar.Across
public import UniqueCFT.Lattice.Curve.ArmCover
import Mathlib.Tactic.Linarith

/-! A negative folded tilt is the exchanged transverse contact.
For a positive tilt the half turn puts both wings in the required
frame without changing the unit disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Entropy.Sweep Collar.Band

variable {η ρ : ℝ} {U V : Set ℂ}

def turn (U : Set ℂ) := (fun z : ℂ => -z) ⁻¹' U

theorem turn_frame : Curve.frame (-1) 0 = fun z : ℂ => -z := by
  funext z
  simp [Curve.frame,rotation_apply]

theorem turn_disk : turn (ball 0 1) = ball 0 1 := by
  ext z
  simp [turn]

theorem turn_twice (U : Set ℂ) : turn (turn U) = U := by
  ext z
  simp [turn]

theorem turn_cover (h : Narrow.CurveCover (frontier U)) :
    Narrow.CurveCover (frontier (turn U)) := by
  have hc := Curve.cover_frame (-1) 0 h
  rw [turn_frame] at hc
  exact hc

theorem turn_windows (h : Curve.Windows (ball 0 1) U V) :
    Curve.Windows (ball 0 1) (turn U) (turn V) := by
  have hw := h.frame (-1) 0
  rw [turn_frame] at hw
  change Curve.Windows (turn (ball 0 1)) (turn U) (turn V) at hw
  rwa [turn_disk] at hw

namespace Twin

variable (p : Twin η ρ U V)
include p

theorem across_swap (hη : η < 0) :
    Sector (-η) (√(1-η^2)) ∧ AcrossDisk 1 (-η) (√(1-η^2)) ρ V U := by
  obtain ⟨hu,hb,_⟩ := bent_norm p.tilt
  have he (z : ℂ) : across (-η) (√(1-η^2)) z = -(bent η z) := by
    unfold across bent
    ring
  refine ⟨⟨neg_pos.mpr hη,by linarith only [hb],by rw [neg_sq,add_comm,hu]⟩,?_,?_⟩
  · intro z hz
    obtain ⟨hc,hn⟩ := p.second z hz
    exact ⟨le_of_not_gt (fun h => disjoint_left.mp p.right hz (mem_ball_zero_iff.mpr h)),
      by linarith only [hn],by rw [he]; linarith only [hc]⟩
  intro z hz
  obtain ⟨hc,hn⟩ := p.first z hz
  exact ⟨le_of_not_gt (fun h => disjoint_left.mp p.left hz (mem_ball_zero_iff.mpr h)),
    by linarith only [hn],by rw [he]; linarith only [hc]⟩

theorem across_turn (hη : 0 < η) :
    Sector η (√(1-η^2)) ∧ AcrossDisk 1 η (√(1-η^2)) ρ (turn U) (turn V) := by
  obtain ⟨hu,hb,_⟩ := bent_norm p.tilt
  have he (z : ℂ) : across η (√(1-η^2)) z = bent η (-z) := by
    simp only [across,bent,Complex.neg_re,Complex.neg_im,abs_neg]
    ring
  have hm {A : Set ℂ} (hd : Disjoint A (ball 0 1)) {z : ℂ} (hz : -z ∈ A) :
      1 ≤ ‖z‖ := le_of_not_gt fun h =>
    disjoint_left.mp hd hz (mem_ball_zero_iff.mpr (by rwa [norm_neg]))
  refine ⟨⟨hη,by linarith only [hb],by rw [add_comm,hu]⟩,?_,?_⟩
  · intro z hz
    obtain ⟨hc,hn⟩ := p.first (-z) hz
    rw [norm_neg] at hn
    exact ⟨hm p.left hz,by linarith only [hn],by rwa [he]⟩
  intro z hz
  obtain ⟨hc,hn⟩ := p.second (-z) hz
  rw [norm_neg] at hn
  exact ⟨hm p.right hz,by linarith only [hn],by rwa [he]⟩

end Twin
end UniqueCFT.Geometry.Roll
end
