module

public import UniqueCFT.Entropy.Loop.Turn.Graph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rotated arc and its terminal tangent have a common support
function. Every horizontal coordinate on the arm has an active
support, including the junction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {s t β x y θ ψ : ℝ}

def component (s t θ x y : ℝ) :=
  sin (t+θ)*(x+s*sin t) + cos (t+θ)*(s*cos t-y)

theorem AtAngle.beta (h : AtAngle s t β) : β ∈ Ioo 0 π :=
  ⟨h.2.2.1,by linarith only [h.2.1,h.2.2.2,two_le_pi]⟩

theorem AtAngle.cos_add (h : AtAngle s t β) (hθ : θ ∈ Icc 0 β) :
    0 < cos (t+θ) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [h.2.1,hθ.1,two_le_pi],
    by linarith only [hθ.2,h.2.2.2,two_le_pi]⟩

theorem component_eq (s t θ x y : ℝ) :
    component s t θ x y = sin (t+θ)*x - cos (t+θ)*y + s*cos θ := by
  have he := congrArg (fun a => s*a) (cos_sub (t+θ) t)
  rw [add_sub_cancel_left] at he
  unfold component
  linarith only [he]

theorem component_line (h : AtAngle s t β) (x : ℝ) :
    component s t β x (line s t β x) = s := by
  rw [component_eq,line,mul_div_cancel₀ _ (h.cos_add (right_mem_Icc.mpr h.beta.1.le)).ne']
  ring

theorem join_contact (h : AtAngle s t β) (hx : 0 ≤ x) (hu : x ≤ joinX s t β) :
    ∃ θ ∈ Icc 0 β, x = joinX s t θ ∧ arc s t x = s*cos t - s*cos (t+θ) := by
  have hp : x ∈ Icc (joinX s t 0) (joinX s t β) := by simpa [joinX] using And.intro hx hu
  have hc : Continuous (joinX s t) := by unfold joinX; fun_prop
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc h.beta.1.le hc.continuousOn hp
  have hx' : x+s*sin t = s*sin (t+θ) := by rw [← he,joinX]; ring
  have hv : s^2 - (x+s*sin t)^2 = (s*cos (t+θ))^2 := by
    rw [hx',mul_pow,mul_pow]
    linarith only [congrArg (fun a => s^2*a) (sin_sq_add_cos_sq (t+θ))]
  refine ⟨θ,hθ,he.symm,?_⟩
  rw [arc,hv,sqrt_sq (mul_pos h.1 (h.cos_add hθ)).le]

theorem component_join (s t ψ θ : ℝ) :
    component s t θ (joinX s t ψ) (s*cos t - s*cos (t+ψ)) = s*cos (ψ-θ) := by
  rw [component,joinX,sub_sub_cancel,
    show ψ-θ = (t+ψ)-(t+θ) by ring,cos_sub]
  ring

theorem component_line_le (h : AtAngle s t β) (hx : joinX s t β ≤ x)
    (hθ : θ ∈ Icc 0 β) : component s t θ x (line s t β x) ≤ s := by
  have hc := h.cos_add (right_mem_Icc.mpr h.beta.1.le)
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2)
    ((sub_le_self _ hθ.1).trans h.beta.2.le)
  have hp := mul_nonneg (sub_nonneg.mpr hx) hs
  have hq := mul_nonneg (mul_pos h.1 hc).le (sub_nonneg.mpr (cos_le_one (β-θ)))
  rw [show β-θ = (t+β)-(t+θ) by ring,sin_sub,joinX] at hp
  rw [show β-θ = (t+β)-(t+θ) by ring,cos_sub] at hq
  have he := congrArg (fun a => cos (t+θ)*a) (component_line h x)
  have hw := congrArg (fun a => s*cos (t+θ)*a) (sin_sq_add_cos_sq (t+β))
  apply le_of_mul_le_mul_left _ hc
  unfold component at he ⊢
  linarith only [hp,hq,he,hw]

theorem component_graph (h : AtAngle s t β) (hx : 0 ≤ x) :
    (∀ θ ∈ Icc 0 β, component s t θ x (graph s t β x) ≤ s) ∧
    ∃ θ ∈ Icc 0 β, component s t θ x (graph s t β x) = s := by
  rcases le_or_gt x (joinX s t β) with hu|hu
  · obtain ⟨ψ,hψ,he,ha⟩ := join_contact h hx hu
    rw [graph,ite_eq_left hu,ha,he]
    refine ⟨fun θ _ => ?_,ψ,hψ,?_⟩
    · rw [component_join]
      exact mul_le_of_le_one_right h.1.le (cos_le_one _)
    rw [component_join,sub_self,cos_zero,mul_one]
  rw [graph,ite_eq_right hu.not_ge]
  exact ⟨fun _ hθ => component_line_le h hu.le hθ,
    β,right_mem_Icc.mpr h.beta.1.le,component_line h x⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
