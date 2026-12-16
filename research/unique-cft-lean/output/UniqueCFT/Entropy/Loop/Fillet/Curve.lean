module

public import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Along an arbitrary differentiable variation of the moving radius
and the opening, both formulas have the same derivative on the join. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real

variable {s β : ℝ → ℝ} {t ds dβ x u : ℝ}

theorem depth_deriv (hs : HasDerivAt s ds t) (hb : HasDerivAt β dβ t) (u : ℝ) :
    HasDerivAt (fun y => depth (s y) u (β y))
      (ds*(1 - cos (β t)) + dβ*((s t + u)*sin (β t))) t := by
  apply ((hs.add_const u).mul (hb.cos.const_sub 1)).congr_deriv
  ring

theorem coord_deriv (hs : HasDerivAt s ds t) (hb : HasDerivAt β dβ t) (u x : ℝ) :
    HasDerivAt (fun y => coord (s y) u (β y) x)
      (ds*sin (β t) + (s t + u)*(cos (β t)*dβ)) t :=
  ((hs.add_const u).mul hb.sin).const_add x

private theorem arc_calc {s β θ : ℝ} (hs : 0 < s) (hc : 0 < cos θ) (ds dβ u : ℝ) :
    ds*(1-cos β) + dβ*((s+u)*sin β) - ds +
      (2*s*ds - 2*(s*sin θ)*(ds*sin β + (s+u)*(cos β*dβ))) / (2*(s*cos θ)) =
    ds*((1-cos (β-θ))/cos θ) + dβ*((s+u)*sin (β-θ)/cos θ) := by
  rw [cos_sub,sin_sub]
  field_simp
  ring

theorem arc_deriv (hs : HasDerivAt s ds t) (hb : HasDerivAt β dβ t)
    (hp : 0 < s t) (ha : β t ∈ Icc 0 (1/2))
    (hx : coord (s t) u (β t) x ∈ Icc 0 (s t*sin (β t))) :
    HasDerivAt (fun y => arcHeight (s y) u (β y) x)
      (ds*velS (s t) u (β t) x + dβ*velB (s t) u (β t) x) t := by
  let θ := phase (s t) u (β t) x
  have ht : θ ∈ Icc 0 (β t) := phase_mem ha _ _ _
  have hc : 0 < cos θ :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans ha.2⟩)
  have he : coord (s t) u (β t) x = s t*sin θ := (phase_arc hp hx).symm
  have hv : √((s t)^2 - coord (s t) u (β t) x ^2) = s t*cos θ := by
    rw [he,arc_sqrt hp hc.le]
  have hd : (s t)^2 - coord (s t) u (β t) x ^2 ≠ 0 := by
    intro hz
    rw [hz,sqrt_zero] at hv
    exact (mul_pos hp hc).ne hv
  have hr := ((hs.fun_pow 2).sub ((coord_deriv hs hb u x).fun_pow 2)).sqrt hd
  apply (((depth_deriv hs hb u).sub hs).add hr).congr_deriv
  simp only [Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [hv,he]
  exact arc_calc hp hc ds dβ u

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
