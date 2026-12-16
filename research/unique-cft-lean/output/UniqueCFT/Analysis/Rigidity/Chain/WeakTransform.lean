module

public import UniqueCFT.Analysis.Rigidity.Chain.Transform
public import UniqueCFT.Analysis.Rigidity.Chain.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weak primitive acquires two factors of the norm of the
inverse coordinate map. Only the length and the residual are
rescaled in this estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → E} {ω : Form E} {C : ℝ}
    (e : F ≃L[ℝ] E)

theorem push_weak_primitive {H : F → ℝ}
    (h : WeakPrimitive (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) (pull e ω) H C) :
    WeakPrimitive S (fun x => ‖f x‖) ω (fun x => H (e.symm x)) (C*(scale e.symm)^2) := by
  have hc := h.nonneg
  have ha := scale_pos e.symm
  have hm (x : E) (hx : x ∈ S) : e.symm x ∈ e ⁻¹' S := by
    rwa [mem_preimage,e.apply_symm_apply]
  refine ⟨by positivity,?_,?_⟩
  · intro x hx hz
    exact h.vanishes _ (hm x hx) (by rw [e.apply_symm_apply,norm_eq_zero.mp hz,map_zero,norm_zero])
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h.close ε hε
  refine ⟨δ/scale e.symm,div_pos hδ ha,?_⟩
  intro x hx y hy hxy
  have hg : ‖e.symm y-e.symm x‖ ≤ scale e.symm*‖y-x‖ := by
    rw [← map_sub]
    exact scale_bound e.symm _
  have ht := hd _ (hm x hx) _ (hm y hy) (hg.trans ((le_div_iff₀' ha).mp hxy))
  rw [edge_pull,e.apply_symm_apply,e.apply_symm_apply] at ht
  have h₁ : ‖e.symm (f x)‖+‖e.symm (f y)‖+ε ≤ scale e.symm*(‖f x‖+‖f y‖+ε) := by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (scale_bound _ _) (scale_bound _ _))
      (le_mul_of_one_le_left hε.le (scale_ge _))
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) hg
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

end UniqueCFT.Rigidity.Chain
end
