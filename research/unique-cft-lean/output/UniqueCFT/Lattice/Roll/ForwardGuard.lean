module

public import UniqueCFT.Lattice.Roll.ForwardSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both one-sided annular bases, including the common two terminal
disks. Strict buffering survives on the radial cut because every
point on that cut in the annulus belongs to a terminal disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Real Narrow Entropy.Sweep.Curve

def guardBand (η ρ : ℝ) (i : Bool) : Set ℂ :=
  (ball 0 1 \ closedBall 0 (1-ρ/2)) ∩ {z | 0 < orient i (bent η z)}

def guardBase (η ρ : ℝ) (i : Bool) := joint η ρ ∪ guardBand η ρ i

def guardRest (η ρ : ℝ) (i : Bool) := guardBand η ρ (!i) \ closure (joint η ρ)

def outer (U V : Set ℂ) (i : Bool) := if i then V else U

variable {η ρ σ : ℝ} {i : Bool} {z : ℂ}

theorem guard_false (η ρ : ℝ) : guardBase η ρ false = halfDisk η ρ := rfl

theorem signed_continuous (η : ℝ) (i : Bool) : Continuous (fun z => orient i (bent η z)) := by
  cases i
  · exact bent_continuous η
  exact (bent_continuous η).neg

theorem guardBand_open (η ρ : ℝ) (i : Bool) : IsOpen (guardBand η ρ i) :=
  (isOpen_ball.sdiff isClosed_closedBall).inter (isOpen_lt continuous_const (signed_continuous η i))

theorem guardBase_open (η ρ : ℝ) (i : Bool) : IsOpen (guardBase η ρ i) :=
  (joint_open _ _).union (guardBand_open _ _ _)

theorem guardRest_open (η ρ : ℝ) (i : Bool) : IsOpen (guardRest η ρ i) :=
  (guardBand_open _ _ _).sdiff isClosed_closure

theorem guardBase_inside (hρ : ρ ∈ Ioc 0 (1/32)) : guardBase η ρ i ⊆ ball 0 1 := by
  rintro z (hz|hz)
  · exact half_inside hρ (Or.inl hz)
  exact hz.1.1

theorem guardRest_inside (η ρ : ℝ) (i : Bool) : guardRest η ρ i ⊆ ball 0 1 :=
  fun _ hz => hz.1.1.1

theorem guardBase_curve (hη : |η| ≤ 1/8) (ρ : ℝ) (i : Bool) :
    CurveCover (frontier (guardBase η ρ i)) := by
  refine Entropy.Sweep.ArcLoop.Reverse.cover_union (joint_curve _ _) ?_
  have hc := Entropy.Sweep.ArcLoop.Reverse.cover_diff disk_curve
    ((CurveCover.sphere (0:ℂ) (1-ρ/2)).mono frontier_closedBall_subset_sphere)
  refine (hc.union (bent_line hη 0)).mono ?_
  intro z hz
  rcases frontier_inter_subset _ _ hz with hu|hv
  · exact Or.inl hu.1
  have hs : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono sdiff_subset hv.1))
  have he := (frontier_lt_subset_eq continuous_const (signed_continuous η i) hv.2).symm
  have hh : bent η z = 0 := by
    cases i <;> simpa only [orient,Bool.false_eq_true,ite_false,ite_true,neg_eq_zero] using he
  exact Or.inr ⟨hh,by linarith only [hs]⟩

theorem guardBase_strict (hη : |η| ≤ 1/8) (hρ : 0 < ρ)
    (hσ : σ ∈ Ioc 0 (1/32)) (h : ρ < σ) (hz : z ∈ closure (guardBase η ρ i)) :
    (zoom ρ/zoom σ) • z ∈ guardBase η σ i := by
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
  rw [guardBase,joint,closure_union,closure_union] at hz
  rcases hz with (hz|hz)|hz
  · exact Or.inl (Or.inl (port_spread hs ht hz))
  · exact Or.inl (Or.inr (port_spread hs ht hz))
  have hu : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall
    (closure_mono (inter_subset_left.trans sdiff_subset) hz))
  have hl : 1-ρ/2 ≤ ‖z‖ := by
    have hi : closure (guardBand η ρ i) ⊆ (ball 0 (1-ρ/2))ᶜ :=
      closure_minimal (fun _ hy hw => hy.1.2 (ball_subset_closedBall hw)) isOpen_ball.isClosed_compl
    exact le_of_not_gt fun h => hi hz (mem_ball_zero_iff.mpr h)
  have hi : closure (guardBand η ρ i) ⊆ {w | 0 ≤ orient i (bent η w)} :=
    closure_minimal (fun _ hx => (show 0 < orient i (bent η _) from hx.2).le)
      (isClosed_le continuous_const (signed_continuous η i))
  have hu' : ‖s • z‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le hu).trans_lt hs.2
  have hl' : 1-σ/2 < ‖s • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hv.trans_le (mul_le_mul_of_nonneg_left hl hs.1.le)
  have hn : 0 ≤ orient i (bent η (s • z)) := by
    rw [show bent η (s • z) = s*bent η z by
      simp only [bent,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hs.1]
      ring]
    rw [show orient i (s*bent η z) = s*orient i (bent η z) by cases i <;> simp [orient]]
    exact mul_nonneg hs.1.le (hi hz)
  rcases hn.eq_or_lt with he|he
  · have hh : bent η (s • z) = 0 := by
      cases i <;> simpa only [orient,Bool.false_eq_true,ite_false,ite_true,neg_eq_zero] using he.symm
    exact Or.inl (on_axis hη hσ hl' hu' hh)
  exact Or.inr ⟨⟨mem_ball_zero_iff.mpr hu',
    fun h => hl'.not_ge (mem_closedBall_zero_iff.mp h)⟩,he⟩

end UniqueCFT.Geometry.Roll.Twin
end
