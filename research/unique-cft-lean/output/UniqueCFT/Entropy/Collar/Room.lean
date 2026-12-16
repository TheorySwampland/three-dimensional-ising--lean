module

public import UniqueCFT.Entropy.Collar.Swivel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict open bounds extend the two wings past their closed
supports. Their intersection with the exterior of the disk will be
approximated from inside by finitely many round windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Real Metric UniqueCFT.Entropy.Sweep

def rearRoom (R b : ℝ) :=
  {z : ℂ | ‖z‖ < 12*R ∧ 0 < cross b z ∧ Chart.height R z < 68*Chart.gap R z ∧
    2*(8*b*(2*R*z.re)) < Chart.gap R z}

def frontRoom (R b h : ℝ) :=
  {z : ℂ | ‖z‖ < 12*R ∧ cross b z < 0 ∧ Chart.height R z < 68*Chart.gap R z ∧
    2*Chart.gap R z < 8*b*(2*R*z.re) ∧ Chart.height R z < (h/R)*68*(8*b*(2*R*z.re))}

private theorem gap_continuous (R : ℝ) : Continuous (Chart.gap R) := by
  unfold Chart.gap
  fun_prop

private theorem height_continuous (R : ℝ) : Continuous (Chart.height R) := by
  simp only [funext (Chart.height_norm R)]
  fun_prop

theorem open_rearRoom (R b : ℝ) : IsOpen (rearRoom R b) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_cross b)).inter
      ((isOpen_lt (height_continuous R) ((gap_continuous R).const_mul _)).inter
        (isOpen_lt (by fun_prop) (gap_continuous R))))

theorem open_frontRoom (R b h : ℝ) : IsOpen (frontRoom R b h) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (continuous_cross b) continuous_const).inter
      ((isOpen_lt (height_continuous R) ((gap_continuous R).const_mul _)).inter
        ((isOpen_lt ((gap_continuous R).const_mul _) (by fun_prop)).inter
          (isOpen_lt (height_continuous R) (by fun_prop)))))

variable {R b δ h : ℝ} {z : ℂ}

theorem outside_rear (hR : 0 < R) :
    rearRoom R b \ closedBall 0 R ⊆ Chart.rear R (8*b) 68 := by
  rintro z ⟨hz,hn⟩
  exact ⟨lt_of_not_ge fun hh => hn ((Chart.mem_closed_iff hR).mpr hh),hz.2.2.1.le,hz.2.2.2.le⟩

theorem outside_front (hR : 0 < R) :
    frontRoom R b h \ closedBall 0 R ⊆ Chart.front R (8*b) 68 (h/R) := by
  rintro z ⟨hz,hn⟩
  exact ⟨lt_of_not_ge fun hh => hn ((Chart.mem_closed_iff hR).mpr hh),
    hz.2.2.1.le,hz.2.2.2.1.le,hz.2.2.2.2.le⟩

namespace Short

variable (g : Short R b δ h)
include g

theorem rear_room : reserve R b δ ⊆ rearRoom R b := by
  intro z hz
  have he := hz.2.2.1
  have hh := mul_pos (sq_pos_of_pos g.initial) (sq_pos_of_pos g.toValid.shift_pos)
  refine ⟨by linarith only [hz.2.1,g.initial],g.toValid.rear_sign g.initial hz,?_,?_⟩
  · linarith only [he.parabola,he.lower,hh]
  linarith only [he.side,he.lower,hh]

theorem crown_radius (hz : z ∈ crown R b δ h) : R < ‖z‖ ∧ ‖z‖ ≤ 2*R := by
  obtain ⟨v,⟨hv,hn⟩,rfl⟩ := hz
  rw [LinearIsometryEquiv.norm_map]
  have hh := Roll.Linear.swept_ball g.run.slope.1.le hv
  rw [mem_ball,dist_zero_right] at hh
  exact ⟨lt_of_not_ge fun he => hn (mem_closedBall_zero_iff.mpr he),
    by linarith only [hh,g.short,g.initial]⟩

theorem crown_compact : IsCompact (closure (crown R b δ h)) :=
  (isBounded_iff_forall_norm_le.mpr ⟨2*R,fun _ hz => (g.crown_radius hz).2⟩).isCompact_closure

private theorem crown_projection (hz : z ∈ crown R b δ h) :
    R*(slope b δ-sin (axis b+tilt δ)) ≤ cos (axis b+tilt δ)*z.re ∧
      Chart.gap R z ≤ 6*b*R*z.re := by
  obtain ⟨v,⟨hv,hn⟩,rfl⟩ := hz
  have he : (pole b δ : ℂ).re = cos (axis b+tilt δ) := by simp [pole,cos_add]
  have hi : (pole b δ : ℂ).im = sin (axis b+tilt δ) := by simp [pole,sin_add,add_comm]
  obtain ⟨h₁,_,h₃,h₄⟩ := g.toValid.direction
  have hp := g.run.projection (pole b δ) (Circle.norm_coe _) (h₃.trans_eq hi.symm)
    (hi.trans_lt h₄) hv (lt_of_not_ge fun hx => hn (mem_closedBall_zero_iff.mpr hx))
  rw [he,hi] at hp
  have ha : 4*cos (axis b+tilt δ) ≤ 6*b := by
    rw [show axis b+tilt δ = π/2-(3*b/2-δ/4) by unfold axis tilt; ring,cos_pi_div_two_sub]
    have hv' : 0 ≤ 3*b/2-δ/4 := by linarith only [g.width.1,g.cut.2]
    linarith only [sin_le hv',g.cut.1]
  have hl := pos_of_mul_pos_right
    ((mul_pos g.initial (sub_pos.mpr h₄)).trans hp.1) h₁.le
  rw [rotation_apply]
  exact ⟨hp.1.le,by linarith only [hp.2,mul_le_mul_of_nonneg_right ha (mul_pos g.initial hl).le]⟩

theorem front_room (hh : 0 < h) : closure (crown R b δ h) ⊆ frontRoom R b h := by
  let E := {z : ℂ | ‖z‖ ≤ 2*R ∧
    R*(slope b δ-sin (axis b+tilt δ)) ≤ cos (axis b+tilt δ)*z.re ∧
    Chart.gap R z ≤ 6*b*R*z.re ∧ Chart.height R z ≤ Chart.gap R z ∧
    Chart.height R z ≤ h/R*(8*b*(2*R*z.re))}
  have hc : IsClosed E := by
    unfold E
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (show Continuous (fun z : ℂ => cos (axis b+tilt δ)*z.re) by fun_prop)).inter
        ((isClosed_le (gap_continuous R) (show Continuous (fun z : ℂ => 6*b*R*z.re) by fun_prop)).inter
          ((isClosed_le (height_continuous R) (gap_continuous R)).inter
            (isClosed_le (height_continuous R) (show Continuous (fun z : ℂ => h/R*(8*b*(2*R*z.re))) by fun_prop)))))
  have he : crown R b δ h ⊆ E := by
    intro z hz
    obtain ⟨ha,hb⟩ := g.crown_projection hz
    have ht := g.crown_front (le_refl (1:ℝ)) hz
    exact ⟨(g.crown_radius hz).2,ha,hb,by simpa only [one_mul] using ht.2.1,
      by simpa only [mul_one] using ht.2.2.2⟩
  intro z hz
  obtain ⟨hn,ha,hb,hc',hd⟩ := closure_minimal he hc hz
  have hx := pos_of_mul_pos_right
    ((mul_pos g.initial (sub_pos.mpr g.toValid.direction.2.2.2)).trans_le ha)
    g.toValid.direction.1.le
  have hp := mul_pos (mul_pos g.width.1 g.initial) hx
  have hg : 0 < Chart.gap R z := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)
  refine ⟨by linarith only [hn,g.initial],g.toValid.front_sign g.initial hx hb,?_,?_,?_⟩
  · linarith only [hg,hc']
  · linarith only [hb,hp]
  linarith only [hd,mul_pos (div_pos hh g.initial) hp]

end Short
end UniqueCFT.Geometry.Collar.Probe
end
