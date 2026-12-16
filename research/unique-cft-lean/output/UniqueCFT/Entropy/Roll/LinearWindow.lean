module

public import UniqueCFT.Geometry.Roll.LinearClock
public import UniqueCFT.Entropy.Inner.Null
public import UniqueCFT.Entropy.Loop.Placement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The selected contact times are almost surely distinct in one
common lattice sample. The initial circle has zero cost, allowing the
terminal separation to be checked outside the closed disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy.Sweep Inner

variable {R κ h η : ℝ} {W : Set ℂ}

theorem window_swept (R : ℝ) (hk : 0 ≤ κ) (s : ℝ) : Window (swept R κ s) :=
  ⟨(swept_open _ _ _).measurableSet,isBounded_ball.subset (swept_ball hk)⟩

theorem window_wing (R : ℝ) (hk : 0 ≤ κ) (s : ℝ) : Window (wing R κ s) :=
  (window_swept R hk s).sdiff (window_ball _ _)

namespace Run

variable (g : Run R κ h)
include g

theorem window_region (hη : 0 < η) : Window (region R κ h η) :=
  ⟨g.region_measurable hη,
    (window_wing R g.slope.1.le h).bounded.subset (g.region_wing hη)⟩

theorem ae_wing (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    ∀ᵐ ω ∂law, Disjoint (sites ω (wing R κ h)) (sites ω W) := by
  have ha := (window_swept R g.slope.1.le h).sdiff (window_closedBall 0 R)
  have he : wing R κ h =ᵐ[volume] swept R κ h \ closedBall 0 R := by
    have hn : ∀ᵐ z : ℂ, z ∉ sphere (0 : ℂ) R := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using volume.addHaar_sphere (0 : ℂ) R
    filter_upwards [hn] with z hz
    simp only [mem_sphere] at hz
    simp only [wing,mem_sdiff,mem_closedBall,mem_ball,le_iff_lt_or_eq,hz,or_false]
  filter_upwards [sites_ae_eq (window_wing R g.slope.1.le h) ha he] with ω hω
  rw [hω]
  exact sites_disjoint ha hw hd ω

theorem ae_entrance (hη : 0 < η) :
    ∀ᵐ ω ∂law, InjOn (fun i => clock R κ (position ω i)) (sites ω (region R κ h η)) := by
  let E := {p : ℂ × ℂ | ‖p.2 - (clock R κ p.1:ℂ)‖ = live R κ (clock R κ p.1)}
  have hc : Measurable (fun p : ℂ × ℂ => clock R κ p.1) :=
    (clock_continuous R κ).measurable.comp measurable_fst
  have hm : MeasurableSet E := measurableSet_eq_fun
    (measurable_snd.sub (Complex.continuous_ofReal.measurable.comp hc)).norm
    (measurable_const.sub (measurable_const.mul hc))
  have hf (x : ℂ) (hx : x ∈ region R κ h η) (w : ℂ) (hw : w ≠ 0) :
      {a : Circle | (x,rotation a w + x) ∈ E}.Finite := by
    obtain ⟨hr,hh,_⟩ := g.marked hη hx
    have hn : x - (clock R κ x:ℂ) ≠ 0 := norm_pos_iff.mp
      ((g.pos (Ioo_subset_Icc_self hr)).trans_eq hh.symm)
    refine (finite_shift_circle hw hn (live R κ (clock R κ x))).subset ?_
    intro a ha
    change ‖rotation a w + (x - (clock R κ x:ℂ))‖ = _
    rw [← add_sub_assoc]
    exact ha
  filter_upwards [ae_distinct_pairs (g.window_region hη) hm hf] with ω hω
  intro i hi j hj he
  by_contra hn
  apply hω i hi j (Ne.symm hn)
  change ‖position ω j - (clock R κ (position ω i):ℂ)‖ = live R κ (clock R κ (position ω i))
  dsimp only at he
  rw [he]
  exact (g.marked hη ((mem_sites (g.window_region hη).bounded).mp hj)).2.1

end Run
end UniqueCFT.Geometry.Roll.Linear
end
