module

public import UniqueCFT.Analysis.Rigidity.Chain.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the two local estimates through a linear isomorphism.
The triangle estimate moves to Euclidean coordinates. The primitive
is then transported back, including both factors of length and the
factor from the residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → E} {ω : Form E} {σ : ℝ → ℝ} {K C : ℝ}
    (e : F ≃L[ℝ] E)

def scale (e : F ≃L[ℝ] E) := ‖(e : F →L[ℝ] E)‖+1

theorem scale_ge : 1 ≤ scale e := le_add_of_nonneg_left (norm_nonneg _)

theorem scale_pos : 0 < scale e := one_pos.trans_le (scale_ge e)

theorem scale_bound (x : F) : ‖e x‖ ≤ scale e*‖x‖ :=
  (e : F →L[ℝ] E).le_of_opNorm_le (lt_add_one _).le _

theorem scale_inverse (x : E) : ‖x‖ ≤ scale e*‖e.symm x‖ := by
  simpa only [e.apply_symm_apply] using scale_bound e (e.symm x)

def pull (ω : Form E) (x : F) := (ω (e x)).comp (e : F →L[ℝ] E)

theorem edge_pull (ω : Form E) (x y : F) :
    edge (pull e ω) x y = edge ω (e x) (e y) := by
  simp only [edge,pull,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_sub]

theorem Modulus.scale (h : Modulus σ) {a : ℝ} (ha : 0 ≤ a) :
    Modulus (fun t => σ (a*t)) := by
  refine ⟨fun _ => h.nonneg _,fun _ _ hh => h.mono (mul_le_mul_of_nonneg_left hh ha),?_⟩
  exact h.tendsto.comp (show Tendsto (fun t => a*t) (𝓝 (0:ℝ)) (𝓝 0) by
    have hc : Continuous (fun t : ℝ => a*t) := continuous_const.mul continuous_id'
    exact hc.tendsto' 0 0 (mul_zero _))

theorem Triangles.pullback (h : Triangles S (fun x => ‖f x‖) ω K σ)
    (hk : 0 ≤ K) (hσ : Modulus σ) :
    Triangles (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) (pull e ω)
      (K*(scale e)^3) (fun t => σ (scale e*t)) := by
  intro x hx y hy z hz d h₁ h₂
  have ha := (scale_pos e).le
  have hd (u : F) : ‖e u-e x‖ ≤ scale e*‖u-x‖ := by
    rw [← map_sub]
    exact scale_bound e _
  rw [edge_pull,edge_pull,edge_pull]
  apply (h _ hx _ hy _ hz (scale e*d) ((hd y).trans (mul_le_mul_of_nonneg_left h₁ ha))
    ((hd z).trans (mul_le_mul_of_nonneg_left h₂ ha))).trans
  have he : ‖f (e x)‖+σ (scale e*d) ≤
      scale e*(‖e.symm (f (e x))‖+σ (scale e*d)) := by
    rw [mul_add]
    exact add_le_add (scale_inverse e _) (le_mul_of_one_le_left (hσ.nonneg _) (scale_ge e))
  have hm := mul_le_mul_of_nonneg_left he hk
  have hh := mul_nonneg hk (add_nonneg (norm_nonneg (f (e x))) (hσ.nonneg (scale e*d)))
  have hb := mul_le_mul hm (hd y) (norm_nonneg _) (hh.trans hm)
  have hc := mul_nonneg hh (norm_nonneg (e y-e x))
  exact (mul_le_mul hb (hd z) (norm_nonneg _) (hc.trans hb)).trans_eq (by ring)

theorem push_primitive {H : F → ℝ}
    (h : Primitive (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) (pull e ω) H C) :
    Primitive S (fun x => ‖f x‖) ω (fun x => H (e.symm x)) (C*(scale e.symm)^3) := by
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
  have h₁ : ‖e.symm x‖+‖e.symm y‖ ≤ scale e.symm*(‖x‖+‖y‖) := by
    rw [mul_add]
    exact add_le_add (scale_bound _ _) (scale_bound _ _)
  have h₂ : ‖e.symm (f x)‖+‖e.symm (f y)‖+ε ≤ scale e.symm*(‖f x‖+‖f y‖+ε) := by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (scale_bound _ _) (scale_bound _ _))
      (le_mul_of_one_le_left hε.le (scale_ge _))
  have h₃ := mul_le_mul_of_nonneg_left h₁ hc
  have h₄ := mul_le_mul h₃ h₂ (by positivity) (by positivity)
  exact ht.trans ((mul_le_mul h₄ hg (norm_nonneg _) (by positivity)).trans_eq (by ring))

end UniqueCFT.Rigidity.Chain
end
