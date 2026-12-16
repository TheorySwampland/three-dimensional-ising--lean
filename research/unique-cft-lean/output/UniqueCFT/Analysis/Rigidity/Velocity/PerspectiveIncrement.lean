module

public import UniqueCFT.Analysis.Rigidity.Velocity.PerspectiveMinimum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common compact convex family permits a different slope at
each point without losing the lower increment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Perspective

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k K m l : ℝ} {x y u v : E}

theorem increment_iff (hl : 0 ≤ l) :
    Increment (m+l) m x y u v ↔
      ‖v-u-m • (y-x)‖^2 ≤ 2*l*⟪v-u-m • (y-x),y-x⟫ := by
  unfold Increment
  rw [show m+l-m = l by ring,add_smul,← sub_sub]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl (norm_nonneg _))]
  rw [norm_sub_sq_real,norm_smul_of_nonneg hl,real_inner_smul_right]
  constructor <;> intro h <;> linarith only [h]

namespace Bundle

variable (B : Bundle E k K)

theorem sharp (hl : 0 < l) (hk : m+l < k)
    (hu : Increment (m+l) m x y u v) :
    let a := (B.best hk x u).1-m
    let b := (B.best hk y v).1-m
    let w := B.project hk y v-B.project hk x u-m • (y-x)
    (a+b-l)*‖w‖^2 ≤ 2*a*b*⟪w,y-x⟫ := by
  let p := B.best hk x u
  let q := B.best hk y v
  let w := B.project hk y v-B.project hk x u-m • (y-x)
  let r := u-B.project hk x u
  let s := v-B.project hk y v
  have ha : l < p.1-m := by linarith only [hk,(B.bounds p (B.mem hk x u)).1]
  have hb : l < q.1-m := by linarith only [hk,(B.bounds q (B.mem hk y v)).1]
  have hx : value q x-B.project hk x u = w-(q.1-m) • (y-x) := by
    change value q x-value p x = value q y-value p x-m • (y-x)-(q.1-m) • (y-x)
    unfold value
    module
  have hy : value p y-B.project hk y v = (p.1-m) • (y-x)-w := by
    change value p y-value q y = (p.1-m) • (y-x)-(value q y-value p x-m • (y-x))
    unfold value
    module
  have hr := B.normal hk x u (B.mem hk y v)
  have hs := B.normal hk y v (B.mem hk x u)
  have he : v-u-m • (y-x) = w+s-r := by unfold w r s; module
  refine estimate hl ha hb he ((increment_iff hl.le).mp hu) ?_ ?_
  · rw [← hx,sub_sub,sub_sub_sub_cancel_right]
    exact hr
  rw [← hy,sub_sub,sub_sub_sub_cancel_right]
  exact hs

theorem project_increment (hl : 0 < l) (hk : m+l < k)
    (hu : Increment (m+l) m x y u v) :
    Increment (m+next l (K-m)) m x y (B.project hk x u) (B.project hk y v) := by
  have hx := B.bounds _ (B.mem hk x u)
  have hy := B.bounds _ (B.mem hk y v)
  have ha : l < (B.best hk x u).1-m := by linarith only [hk,hx.1]
  have hb : l < (B.best hk y v).1-m := by linarith only [hk,hy.1]
  have hM : 0 ≤ next l (K-m) :=
    div_nonneg (sq_nonneg _) (by linarith only [hl,ha,hx.2])
  exact (increment_iff hM).mpr (uniform hl ha hb
    (sub_le_sub hx.2 le_rfl) (sub_le_sub hy.2 le_rfl) (B.sharp hl hk hu))

end Bundle
end UniqueCFT.Rigidity.Velocity.Perspective
end
