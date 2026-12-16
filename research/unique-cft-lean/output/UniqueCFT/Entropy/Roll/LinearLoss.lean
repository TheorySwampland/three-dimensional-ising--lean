module

public import UniqueCFT.Geometry.Roll.LinearShadow
public import UniqueCFT.Entropy.Inner.Radial.Symmetry
public import UniqueCFT.Entropy.Roll.Remote
public import UniqueCFT.Entropy.Roll.LinearWindow
import Mathlib.Tactic.Linarith

/-! Comparison with the exact radial test at the current root. All
earlier disk points missed by the current disk lie in the remote
sector of the thin shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Entropy.Sweep.Roll.Guard

variable {R κ h s θ η y M : ℝ} {A : Set ℂ} {S : Finset Site → ℝ} {z : ℂ}

theorem rooted_integrable (hs : SiteBound S M) (ha : Window A) (z : ℂ) :
    Integrable (fun a => increment S 0 (sites (rootSample a z) A)) orientation := by
  have hm : Measurable (fun a => increment S 0 (sites (rootSample a z) A)) :=
    (measurable_of_countable (increment S 0)).comp
      ((measurable_sites ha).comp (measurable_rootSample.comp
        (measurable_id.prodMk measurable_const)))
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hs _ _)

theorem loss_identity (hs : StripEntropy S M) (ha : Window A)
    (hn : z ∉ A) (hd : ball (0:ℂ) ‖z‖ ⊆ A) :
    loss S A z = rootMean S ‖z‖ - rootCost S A z := by
  rw [loss,rootCost_finite hs.submod hs.site ha hn,← integral_root S ‖z‖ (direction z),
    ← integral_sub (integrable_root hs.site _ _) (rooted_integrable hs.site ha _)]
  apply integral_congr_ae
  filter_upwards with a
  rw [costAt,siteGain_eq,Finset.union_eq_right.mpr (sites_mono ha.bounded hd _),
    root,tangentSites,norm_mul_direction]
  rfl

def shift (s : ℝ) (A : Set ℂ) := {z | z+(s:ℂ) ∈ A}

theorem shift_window (ha : Window A) (s : ℝ) : Window (shift s A) := by
  refine ⟨ha.measurable.preimage (measurable_id.add measurable_const),?_⟩
  obtain ⟨C,hC⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨C+‖(s:ℂ)‖,?_⟩
  intro u hu
  have ht := norm_sub_le (u+(s:ℂ)) (s:ℂ)
  rw [add_sub_cancel_right] at ht
  exact ht.trans (add_le_add (hC _ hu) le_rfl)

theorem shift_root (S : Finset Site → ℝ) (A : Set ℂ) (s : ℝ) (z : ℂ) :
    rootCost S (shift s A) z = rootCost S A (z+(s:ℂ)) := by
  unfold rootCost
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (TwoSided.lower S)
  ext i
  change z + rotation a (embed i) + (s:ℂ) ∈ A ↔ z + (s:ℂ) + rotation a (embed i) ∈ A
  rw [add_right_comm]

theorem mark_translate (R κ s θ : ℝ) :
    capPoint (live R κ s) 0 θ + (s:ℂ) = mark R κ s θ := by
  apply Complex.ext <;> simp [capPoint,mark,add_comm]

namespace Run

variable (g : Run R κ h)
include g

theorem cap_norm (ht : s ∈ Icc 0 h) (θ : ℝ) :
    ‖capPoint (live R κ s) 0 θ‖ = live R κ s := by
  have he := g.mark_radius ht θ
  rwa [← mark_translate,dist_eq_norm,add_sub_cancel_right] at he

theorem shifted_history (ht : s ∈ Icc 0 h) (hy : 4*h ≤ y*R) (hθ : θ ∈ sector κ η) :
    shift s (swept R κ s) ⊆ ball 0 (live R κ s) ∪
      remoteSet y η (capPoint (live R κ s) 0 θ) := by
  intro z hz
  by_cases hu : z ∈ ball (0:ℂ) (live R κ s)
  · exact Or.inl hu
  rw [mem_ball,dist_zero_right,not_lt] at hu
  obtain ⟨ha,hb⟩ := g.remote_shadow ht hy hθ
    (show z + (s:ℂ) ∈ swept R κ s from hz) (by rwa [dist_eq_norm,add_sub_cancel_right])
  rw [dist_eq_norm,add_sub_cancel_right] at ha
  rw [← mark_translate,dist_add_right] at hb
  refine Or.inr ?_
  rw [remoteSet,g.cap_norm ht]
  exact ⟨mem_ball.mpr (by rwa [dist_zero_right]),fun hh => hb.not_gt (mem_ball.mp hh)⟩

theorem history_bound (hs : StripEntropy S M) (ht : s ∈ Icc 0 h)
    (hy : 4*h ≤ y*R) (hη : 0 < η) (hθ : θ ∈ sector κ η) :
    rootMean S (live R κ s) - rootCost S (swept R κ s) (mark R κ s θ) ≤
      remoteLoss S y η (live R κ s) := by
  let z := capPoint (live R κ s) 0 θ
  let A := shift s (swept R κ s)
  have ha : Window A := shift_window (window_swept R g.slope.1.le s) _
  have hz : ‖z‖ = live R κ s := g.cap_norm ht θ
  have hn : z ∉ A := by
    change z + (s:ℂ) ∉ swept R κ s
    rw [show z + (s:ℂ) = mark R κ s θ from mark_translate R κ s θ]
    exact g.mark_out ht ((lt_add_of_pos_right κ hη).trans hθ.2)
  have hd : ball (0:ℂ) ‖z‖ ⊆ A := by
    rw [hz]
    intro w hw
    refine current_disk ht.1 (show w+(s:ℂ) ∈ ball (s:ℂ) (live R κ s) from ?_)
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
  have hh : z ∉ remoteSet y η z :=
    fun hh => hh.2 (mem_ball_self (mul_pos hη (by rw [hz]; exact g.pos ht)))
  have hb := loss_le hs.submod hs.site ha ((remote_probe y η).window z) hh
    (by rw [hz]; exact g.shifted_history ht hy hθ)
  rw [loss_identity hs ha hn hd,remote_rotate,hz] at hb
  unfold A z at hb
  rwa [shift_root,mark_translate] at hb

end Run
end UniqueCFT.Geometry.Roll.Linear
end
