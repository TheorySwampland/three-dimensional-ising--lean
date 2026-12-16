module

public import UniqueCFT.Lattice.Planar.Mixed.AxialComparison
public import UniqueCFT.Lattice.Curve.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common lengths for every cut with the given cone aperture and
quadratic bound. The pole is chosen first. The local tube, transverse
rectangle and probe disk are chosen successively inside it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Set Metric Geometry.Kelvin

structure CrossingScale (l κ b K ρ : ℝ) where
  s : ℝ
  r : ℝ
  d : ℝ
  a : ℝ
  density : 0 < b
  small : b ≤ 1
  probe : 0 < ρ
  pole : 2*r < s
  bend : 8*K*s < b
  radius : 0 < r
  within : r ≤ l
  width : 0 < d
  thin : d ≤ r
  cone : d < κ*(r/2)
  short : 2*a < d
  central : 2*a < b*s/4
  narrow : 2*ρ < a
  transverse : 3*ρ < κ*a

variable {l κ b K ρ : ℝ} {q e z : ℂ}

theorem crossing_scale (hl : 0 < l) (hk : 0 < κ) (hb : 0 < b) (hb' : b ≤ 1)
    (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioo 0 δ, Nonempty (CrossingScale l κ b K ρ) := by
  obtain ⟨s,hs,h₁⟩ := exists_between (show 0 < b/(8*(K+1)) by positivity)
  obtain ⟨r,hr,h₂⟩ := exists_between (show 0 < min l (s/2) by positivity)
  obtain ⟨d,hd,h₃⟩ := exists_between (show 0 < min r (κ*(r/2)) by positivity)
  obtain ⟨a,ha,h₄⟩ := exists_between (show 0 < min (d/2) (b*s/8) by positivity)
  refine ⟨min (a/2) (κ*a/3),by positivity,?_⟩
  intro ρ hρ
  obtain ⟨h₂,h₂'⟩ := lt_min_iff.mp h₂
  obtain ⟨h₃,h₃'⟩ := lt_min_iff.mp h₃
  obtain ⟨h₄,h₄'⟩ := lt_min_iff.mp h₄
  obtain ⟨h₅,h₅'⟩ := lt_min_iff.mp hρ.2
  have h₆ := (lt_div_iff₀ (by positivity : 0 < 8*(K+1))).mp h₁
  exact ⟨s,r,d,a,hb,hb',hρ.1,by linarith only [h₂'],by linarith only [h₆,hs],
    hr,h₂.le,hd,h₃.le,h₃',by linarith only [h₄],by linarith only [h₄'],
    by linarith only [h₅],by linarith only [h₅']⟩

namespace CrossingScale

variable (g : CrossingScale l κ b K ρ)

def region (q e : ℂ) := axialTube q e g.r g.d
def center (q e : ℂ) := q - g.s • e

theorem positive : 0 < g.s := by linarith only [g.pole,g.radius]
theorem length : 0 < g.a := by linarith only [g.narrow,g.probe]
theorem height : ρ ≤ g.d := by linarith only [g.narrow,g.short,g.probe]
theorem inner : 2*g.a < l := g.short.trans_le (g.thin.trans g.within)

theorem point_bound (q : ℂ) (he : ‖e‖ = 1) :
    g.center q e ∉ closure (g.region q e) := by
  intro h
  have hh := mem_closedBall.mp (closure_ball_subset_closedBall
    (closure_mono (axialTube.subset he) h))
  rw [center,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,he,mul_one,
    Real.norm_eq_abs,abs_of_pos g.positive] at hh
  linarith only [hh,g.thin,g.pole]

end CrossingScale
end UniqueCFT.Entropy.Sweep.Curve
end
