module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Plan
import Mathlib.Tactic.Linarith

/-! The outer station is separated from the central tangency by a
distance of order br, including its entire straight contact group. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z : ℂ} {i : Bool}

def anchor : ℂ := ⟨p.u*(p.r-p.ρ),p.c*(p.r-p.ρ)-p.r⟩

theorem center_axis : p.across p.anchor = 0 := by
  rw [p.across_eq]
  simp only [anchor,u]
  ring

theorem center_high : p.high p.anchor = p.r-p.ρ := by
  rw [p.high_eq]
  simp only [anchor,sub_add_cancel]
  linarith only [congrArg (fun t => t*(p.r-p.ρ)) p.unit]

theorem center_norm (z : ℂ) : ‖p.localFrame z‖ = dist z p.anchor := by
  have he : p.place p.anchor = Complex.mk 0 (p.r-p.ρ) :=
    Complex.ext (neg_eq_zero.mp p.center_axis) p.center_high
  rw [frame_eq,← he,← dist_eq_norm,p.place_isometry.dist_eq]

theorem center_re : p.b*p.r ≤ p.anchor.re := by
  have hu := mul_le_mul_of_nonneg_left p.c_ge
    (show 0 ≤ 2*p.b*(p.r-p.ρ) from mul_nonneg (mul_pos two_pos p.pos).le
      (by linarith only [p.room,p.size]))
  change p.b*p.r ≤ 2*p.b*p.c*(p.r-p.ρ)
  linarith only [hu,mul_le_mul_of_nonneg_left p.room p.pos.le,
    mul_pos p.pos p.size]

theorem center_im : |p.anchor.im| ≤ p.b*p.r := by
  change |p.c*(p.r-p.ρ)-p.r| ≤ _
  have hc : 1-p.c ≤ p.u^2 := by
    linarith only [p.unit,mul_nonneg p.c_pos.le (sub_nonneg.mpr p.c_le)]
  have hu := hc.trans (pow_le_pow_left₀ p.u_pos.le p.u_le 2)
  have h₀ := mul_le_mul_of_nonneg_right hu p.rad.le
  have h₁ := mul_le_mul_of_nonneg_right p.small p.length.le
  rw [abs_le]
  refine ⟨?_,?_⟩
  · linarith only [h₀,h₁,mul_le_mul_of_nonneg_right p.c_le p.size.le,p.inside,p.size]
  linarith only [mul_le_mul_of_nonneg_right p.c_le p.rad.le,mul_pos p.c_pos p.size,p.length]

theorem center_cut : p.axisCut p.anchor = 0 := by
  rw [axisCut,p.center_axis,min_eq_right (p.length.le.trans p.center_re),
    min_eq_left (sub_nonneg.mpr p.center_im)]

theorem pad_line (hz : z ∈ p.pad) : |p.axisCut z| < p.ρ := by
  rw [pad,mem_preimage,mem_ball,dist_zero_right,p.center_norm] at hz
  have he := (p.axis_lip z p.anchor).trans_lt hz
  rwa [p.center_cut,sub_zero] at he

theorem core_line (hz : z ∈ p.core) : p.axisCut z = z.re := by
  have ht := p.inner_across
    (show z.re ≤ p.b*p.r by linarith only [(abs_lt.mp hz.2.1).2,p.inside,p.size])
    (by linarith only [(abs_lt.mp hz.2.2.1).1,p.inside,p.size])
  rw [axisCut,min_eq_left (show z.re ≤ p.across z by
    linarith only [ht,p.inside,p.size,(abs_lt.mp hz.2.1).2]),
    min_eq_left (by linarith only [p.inside,p.size,hz.2.2.1,(abs_lt.mp hz.2.1).2])]

theorem narrow_joint (hz : z ∈ p.plan.joint) : |p.axisCut z| < p.ρ := by
  rw [p.joint_eq] at hz
  rcases hz with hz|hz
  · rw [p.core_line hz]
    exact hz.2.1.trans (half_lt_self p.size)
  exact p.pad_line hz

theorem finger_bound (hz : z ∈ p.finger i) : dist z p.anchor ≤ 4*p.ρ := by
  rw [← p.center_norm]
  have he : p.localFrame z ∈ tube p.ρ (-(3*p.ρ)) (3*p.ρ) := by
    cases i
    · exact tube_mono le_rfl (by linarith only [p.size]) _ hz.1
    exact tube_mono (by linarith only [p.size]) le_rfl _ hz.1
  obtain ⟨a,ha,ht⟩ := (mem_tube_iff_exists
    (show -(3*p.ρ) ≤ 3*p.ρ by linarith only [p.size])).mp he
  have hl := norm_le_norm_sub_add (p.localFrame z) (a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hl
  linarith only [hl,ht,abs_le.mpr ha]

theorem bounded (hz : z ∈ p.plan.support) : ‖z‖ + 2*p.plan.δ ≤ p.plan.R := by
  have hu : z ∈ p.pocket ∪ disk p.r := by
    rcases hz with (hz|hz)|hz
    · exact .inl (.inl hz.1)
    · exact .inl (.inr hz.1)
    exact hz.1.elim Or.inr (fun hh => Or.inl hh.1)
  change ‖z‖ + 2*p.δ ≤ p.L+4*p.r
  rw [pocket,union_assoc] at hu
  rcases hu with hx|hx
  · obtain ⟨h₁,h₂,h₃⟩ := p.front_size hx
    have ht := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h₁] at ht
    linarith only [ht,h₂,h₃,p.width,p.outer,p.room,p.thin,p.gap]
  have hh : ‖z-pole p.r‖ < p.L := by
    rcases hx with hx|hx
    · exact hx.2.2.2
    rw [← dist_eq_norm]
    exact (show dist z (pole p.r) < p.r from hx).trans (by linarith only [p.outer,p.rad])
  have he : ‖pole p.r‖ ≤ p.r := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [pole,abs_zero,zero_add,abs_neg,abs_of_pos p.rad,le_refl])
  linarith only [hh,he,norm_le_norm_sub_add z (pole p.r),p.room,p.thin,p.gap]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
