module

public import UniqueCFT.Lattice.Roll.ForwardSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scaled family of half-annuli with two enlarging terminal disks.
Both the outer and inner circles move strictly out of the old set,
and the two apparently fixed radial edges are inside the new disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Real Narrow Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

def ringBand (η ρ : ℝ) : Set ℂ :=
  (ball 0 1 \ closedBall 0 (1-ρ/2)) ∩ {z | 0 < bent η z}

def halfDisk (η ρ : ℝ) := joint η ρ ∪ ringBand η ρ

def zoom (ρ : ℝ) := 1+ρ/4

variable {η ρ σ : ℝ} {z : ℂ}

theorem band_open (η ρ : ℝ) : IsOpen (ringBand η ρ) :=
  (isOpen_ball.sdiff isClosed_closedBall).inter (isOpen_lt continuous_const (bent_continuous η))

theorem half_open (η ρ : ℝ) : IsOpen (halfDisk η ρ) :=
  (joint_open _ _).union (band_open _ _)

theorem half_inside (hρ : ρ ∈ Ioc 0 (1/32)) : halfDisk η ρ ⊆ ball 0 1 := by
  rintro z ((hz|hz)|hz)
  · exact port_inside hρ hz
  · exact port_inside hρ hz
  exact hz.1.1

theorem half_curve (hη : |η| ≤ 1/8) (ρ : ℝ) : CurveCover (frontier (halfDisk η ρ)) := by
  refine Reverse.cover_union (joint_curve _ _) ?_
  have hc := Reverse.cover_diff disk_curve
    ((CurveCover.sphere (0:ℂ) (1-ρ/2)).mono frontier_closedBall_subset_sphere)
  refine (hc.union (bent_line hη 0)).mono ?_
  intro z hz
  rcases frontier_inter_subset _ _ hz with hu|hv
  · exact Or.inl hu.1
  have hs : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono sdiff_subset hv.1))
  exact Or.inr ⟨(frontier_lt_subset_eq continuous_const (bent_continuous η) hv.2).symm,
    by linarith only [hs]⟩

theorem on_axis (hη : |η| ≤ 1/8) (hρ : ρ ∈ Ioc 0 (1/32))
    (hl : 1-ρ/2 < ‖z‖) (hu : ‖z‖ < 1) (he : bent η z = 0) : z ∈ joint η ρ := by
  obtain ⟨o,ho⟩ := up_choice z
  have hh : high η o z = ‖z‖ := by
    have hs := bent_height hη ho
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    have ha := abs_le.mp ((abs_mul η z.re).trans_le
      (mul_le_mul hη ((Complex.abs_re_le_norm z).trans hu.le) (abs_nonneg _) (by norm_num)))
    have hp := mul_nonneg (Real.sqrt_nonneg (1-η^2)) ho
    exact False.elim (by linarith only [h,ha.2,(angle_eq hη o z).2,hρ.2,hl,hp])
  have hp : z ∈ port η ρ o := by
    apply (mem_outerBase hρ.1).mpr
    rw [← bent_eq hη ho,he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    change (high η o z - (1-ρ))^2 < ρ^2
    rw [hh,← sq_abs]
    exact pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith only [hl,hρ.1],
      by linarith only [hu]⟩) (abs_nonneg _) (by decide)
  cases o
  · exact Or.inl hp
  exact Or.inr hp

theorem zoom_pos (hρ : 0 < ρ) : 0 < zoom ρ := by unfold zoom; positivity

theorem half_strict (hη : |η| ≤ 1/8) (hρ : 0 < ρ)
    (hσ : σ ∈ Ioc 0 (1/32)) (h : ρ < σ) (hz : z ∈ closure (halfDisk η ρ)) :
    (zoom ρ/zoom σ) • z ∈ halfDisk η σ := by
  have hp := zoom_pos hρ
  have hq := zoom_pos hσ.1
  let s := zoom ρ/zoom σ
  have hs : s ∈ Ioo 0 1 := ⟨div_pos hp hq,(div_lt_one hq).mpr
    (by unfold zoom; linarith only [h])⟩
  have hb := pow_lt_pow_left₀ h hρ.le (by decide : (2:ℕ) ≠ 0)
  have ht : 1-σ ≤ s*(1-ρ) := by
    unfold s
    rw [div_mul_eq_mul_div,le_div_iff₀ hq]
    unfold zoom
    linarith only [h,hb]
  have hv : 1-σ/2 < s*(1-ρ/2) := by
    unfold s
    rw [div_mul_eq_mul_div,lt_div_iff₀ hq]
    unfold zoom
    linarith only [h,hb]
  rw [halfDisk,joint,closure_union,closure_union] at hz
  rcases hz with (hz|hz)|hz
  · exact Or.inl (Or.inl (port_spread hs ht hz))
  · exact Or.inl (Or.inr (port_spread hs ht hz))
  have hu : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall
    (closure_mono (inter_subset_left.trans sdiff_subset) hz))
  have hl : 1-ρ/2 ≤ ‖z‖ := by
    have hi : closure (ringBand η ρ) ⊆ (ball 0 (1-ρ/2))ᶜ :=
      closure_minimal (fun _ hy hw => hy.1.2 (ball_subset_closedBall hw)) isOpen_ball.isClosed_compl
    exact le_of_not_gt fun h => hi hz (mem_ball_zero_iff.mpr h)
  have hi : closure (ringBand η ρ) ⊆ {w | 0 ≤ bent η w} :=
    closure_minimal (fun _ hz => (show 0 < bent η _ from hz.2).le)
      (isClosed_le continuous_const (bent_continuous η))
  have hu' : ‖s • z‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le hu).trans_lt hs.2
  have hl' : 1-σ/2 < ‖s • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hv.trans_le (mul_le_mul_of_nonneg_left hl hs.1.le)
  have hn : 0 ≤ bent η (s • z) := by
    rw [show bent η (s • z) = s*bent η z by
      simp only [bent,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hs.1]
      ring]
    exact mul_nonneg hs.1.le (hi hz)
  rcases hn.eq_or_lt with he|he
  · exact Or.inl (on_axis hη hσ hl' hu' he.symm)
  exact Or.inr ⟨⟨mem_ball_zero_iff.mpr hu',
    fun h => hl'.not_ge (mem_closedBall_zero_iff.mp h)⟩,he⟩

end UniqueCFT.Geometry.Roll.Twin
end
