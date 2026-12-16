module

public import UniqueCFT.Geometry.Repair.OuterPoint
public import UniqueCFT.Entropy.Loop.Anchor.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the second tangent frame the difference from the point of
contact has exactly the norm of the reversed coordinate. The upper
disk then gives a strict signed-power margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.RepairArc Set Real Metric Sweep.Anchor
open scoped ComplexConjugate

variable {g : Bend} {ρ R r x D : ℝ} {c z : ℂ}

theorem old_chart (g : Bend) (r : ℝ) (z : ℂ) :
    RepairArc.chart r g.α z = g.localAt r z := chart_eq _ _ _

theorem reverse_sample (ht : g.T = R+r) (z : ℂ) :
    RepairArc.chart r g.α z = -g.localAt R (g.rev z) := by
  rw [old_chart,← show g.T-r = R by linarith only [ht],g.local_rev,neg_neg]

theorem reverse_zero (g : Bend) (R : ℝ) :
    -g.localAt R 0 = conj (ray R g.α) := by
  apply Complex.ext <;> simp [g.local_re,g.local_im,ray]; ring

theorem reverse_difference (ht : g.T = R+r) (z : ℂ) :
    ‖RepairArc.chart r g.α z - conj (ray R g.α)‖ = ‖g.rev z‖ := by
  rw [reverse_sample ht,← reverse_zero,neg_sub_neg,← dist_eq_norm,
    Bend.localAt,Bend.localAt,dist_add_right]
  exact ((rotation (Circle.exp (- -g.α))).dist_map 0 (g.rev z)).trans (dist_zero_left _)

theorem reverse_edge (ht : g.T = R+r) (z : ℂ) :
    edge (-R) (RepairArc.chart r g.α z) = edge R (g.rev z) := by
  rw [reverse_sample ht]
  have hh (z : ℂ) : edge (-R) (-z) = edge R z := by
    rw [edge,edge,norm_neg,Complex.neg_im]
    ring
  rw [hh,edge_dist,edge_dist]
  change dist (g.localAt R (g.rev z)) (pole R)^2 - R^2 = _
  rw [g.local_dist]
  rfl

theorem reverse_margin (ht : g.T = R+r) (hR : R ∈ Icc (2:ℝ) 4)
    (hρ : ρ ∈ Ioc 0 (1/1000)) (hz : g.rev z ∈ ball (pole ρ) ρ) :
    100*R*‖RepairArc.chart r g.α z-conj (ray R g.α)‖^2 <
      -edge (-R) (RepairArc.chart r g.α z) := by
  have he : edge ρ (g.rev z) < 0 := by
    rw [edge_dist,sub_neg]
    exact (sq_lt_sq₀ dist_nonneg hρ.1.le).mpr hz
  have hh := (pole_below hz).2.2
  rw [reverse_edge ht,reverse_difference ht,edge]
  rw [edge] at he
  linarith only [he,hh,mul_le_mul_of_nonpos_right hρ.2 hh.le,
    mul_le_mul_of_nonpos_right hR.1 hh.le,mul_le_mul_of_nonneg_right hR.2 (sq_nonneg ‖g.rev z‖)]

theorem upper_local (ht : g.T = R+r) (hR : R ∈ Icc (2:ℝ) 4)
    (ht' : g.α ∈ Icc (0:ℝ) (1/32)) (hd : 1 ≤ D) (hc : ‖c‖ ≤ 1) (hc' : 0 ≤ c.re)
    (hx : 1 ≤ x) (he : x*(2*R*c.im-D) = R) (hρ : ρ ∈ Ioc 0 (1/1000)) :
    ∃ θ ∈ Icc 0 (16*g.α), ∀ z, g.rev z ∈ ball (pole ρ) ρ →
      ∀ w, Relates D c (RepairArc.chart r g.α z) w →
        w ∈ ball (pole x + (x+1/10) • asComplex (normal θ)) (1/10) := by
  let p := conj (ray R g.α)
  let q := p / ((D:ℂ)+c*p)
  have hR' : 0 < R := by linarith only [hR.1]
  have hp : ‖p‖ ≤ 4*g.α := by simpa only [p,Complex.norm_conj] using opposite_size hR ht'.1
  have hp' : ‖p‖ ≤ 1/8 := by linarith only [hp,ht'.2]
  have hn : (D:ℂ)+c*p ≠ 0 := by
    have hl := norm_sub_le_norm_add (D:ℂ) (c*p)
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hd),norm_mul] at hl
    exact norm_pos_iff.mp (by linarith only [hl,hd,hp',mul_le_of_le_one_left (norm_nonneg p) hc])
  have hq : Relates D c p q := div_mul_cancel₀ p hn
  have hs : 0 ≤ p.re := (mul_pos hR' g.sine).le
  have hv : edge (-R) p = 0 := by
    have hu := reverse_edge ht (g.rev 0)
    rw [reverse_sample ht,Layout.rev_rev,reverse_zero] at hu
    simpa [p,edge] using hu
  obtain ⟨θ,hθ,he'⟩ := hq.outer_angle hd hc hc' hp' hs hv hR' hx he
  refine ⟨θ,⟨hθ.1,by linarith only [hθ.2,hp]⟩,fun z hz w hw => ?_⟩
  exact outer_ball (zero_lt_one.trans_le hx) he'
    (hw.large hq hd hc (by linarith only [hp']) hR' hx he (reverse_margin ht hR hρ hz))

end UniqueCFT.Entropy.Repair
end
