module

public import UniqueCFT.Analysis.Rigidity.Velocity.BlendSharp
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleField
public import UniqueCFT.Analysis.Rigidity.Velocity.Shared
import Mathlib.Tactic.Module

/-! One radial field at a center fits all nested balls, with the
same velocity at the center and a common monotone chord bound.
At each point the error in fitting its true admissible body is
proportional to its distance from the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε R r : ℝ} {x u : E} {b : ℝ → ℝ}

def Blend.field (b : ℝ → ℝ) (x u y : E) := u + ray b (y-x)

theorem Blend.field_at_center (b : ℝ → ℝ) (x u : E) : field b x u x = u := by
  simp [field,ray]

theorem Blend.field_increment (h : Blend b C ε) (hε : 0 ≤ ε) (x u y z : E) :
    Increment ((C+1-ε)/2) (1-ε) y z (field b x u y) (field b x u z) := by
  have ht := h.sharp hε (y-x) (z-x)
  unfold Increment at ht ⊢
  rw [field,field,add_sub_add_left_eq_sub]
  rwa [sub_sub_sub_cancel_right] at ht

namespace Ball

theorem Profile.shared_shift (h : Profile F C ε R x u b) (hn : ∀ x, 0 ≤ F x)
    (hr : r ∈ Ioc (0:ℝ) R) :
    -u - b (Real.log r) • x ∈ shared F C (b (Real.log r)) (2*ε*r) (closedBall x r) x := by
  refine ⟨?_,fun y hy => ?_⟩
  · rw [add_sub_cancel]
    exact h.1.positive hn
  obtain ⟨v,hv,_,he⟩ := Fitted.positive (b := (u,b (Real.log r))) (h.fitted hr hy) hn
  refine ⟨v,hv,?_⟩
  rwa [show v-(b (Real.log r) • y+(-u-b (Real.log r) • x)) =
    v-(-u)-b (Real.log r) • (y-x) by module]

structure Centered (F : E → ℝ) (C ε R : ℝ) (x u : E) (b : ℝ → ℝ) : Prop where
  center : u ∈ body F C x
  rate : Blend b C ε
  increment : ∀ y z, Increment ((C+1-ε)/2) (1-ε) y z
    (Blend.field b x u y) (Blend.field b x u z)
  nested : ∀ r ∈ Ioc (0:ℝ) R,
    u - b (Real.log r) • x ∈ shared F C (b (Real.log r)) (2*ε*r) (closedBall x r) x
  fitted : ∀ y ∈ closedBall x R, ∃ v ∈ body F C y, link C x y u v ∧
    ‖v - Blend.field b x u y‖ ≤ 2*ε*‖y-x‖
  tested : ∀ y ∈ closedBall x R,
    F y ≤ fderiv ℝ F y (Blend.field b x u y) + ‖fderiv ℝ F y‖ * (2*ε*‖y-x‖)

theorem Profile.centered (h : Profile F C ε R x u b) (hε : 0 ≤ ε)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) : Centered F C ε R x (-u) b := by
  refine ⟨h.1.positive hn,h.2.1,h.2.1.field_increment hε x (-u),fun _ hr => h.shared_shift hn hr,
    fun y hy => ?_,fun _ hy => h.halfspace hz hy⟩
  obtain ⟨v,hv,hl,he⟩ := h.positive hz hn hy
  exact ⟨v,hv,hl,by rw [Blend.field,sub_add_eq_sub_sub]; exact he⟩

theorem centered_field [FiniteDimensional ℝ E] (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R, ∃ u b, Centered F C ε R x u b := by
  obtain ⟨C,hC,R,hR,h⟩ := blend_scales hF hz hn hε
  refine ⟨C,hC,R,hR,fun x hx => ?_⟩
  obtain ⟨u,b,hb⟩ := h x hx
  exact ⟨-u,b,hb.centered hε.le hz hn⟩

end Ball
end UniqueCFT.Rigidity.Velocity
end
