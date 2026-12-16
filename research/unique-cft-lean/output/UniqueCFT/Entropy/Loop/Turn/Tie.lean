module

public import UniqueCFT.Entropy.Loop.Turn.Vertex
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The root lies away from the arc center. Ties at another site are
confined to the two null events for one circle and one line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory

variable {s t β : ℝ} {z : ℂ}

def arcCenter (s t : ℝ) := Complex.mk (s*sin t) (-(s*cos t))

theorem AtAngle.edge_location (h : AtAngle s t β)
    (hx : 0 ≤ -z.re) (hy : -z.im = graph s t β (-z.re)) :
    dist z (arcCenter s t) = s ∨
      -sin (t+β)*z.re + cos (t+β)*z.im = s*(1-cos β) := by
  unfold graph at hy
  split at hy
  · rename_i hu
    obtain ⟨θ,_,he,hv⟩ := join_contact h hx hu
    rw [hv] at hy
    have h₁ : z.re - s*sin t = -(s*sin (t+θ)) := by
      rw [joinX] at he
      linarith only [he]
    have h₂ : z.im - -(s*cos t) = s*cos (t+θ) := by linarith only [hy]
    left
    rw [← sq_eq_sq₀ dist_nonneg h.1.le,dist_eq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im,arcCenter]
    dsimp only
    rw [h₁,h₂]
    linarith only [congrArg (fun a => s^2*a) (sin_sq_add_cos_sq (t+θ))]
  right
  have he := component_line h (-z.re)
  rw [← hy,component_eq] at he
  linarith only [he]

theorem AtAngle.untied (h : AtAngle s t β) :
    ∀ z : ℂ, 0 < -z.re → -z.im = graph s t β (-z.re) →
      ∀ᵐ v ∂orientation, ∀ i : Site, i ≠ 0 → 0 < -(z + rotation v (embed i)).re →
        -(z + rotation v (embed i)).im ≠ graph s t β (-(z + rotation v (embed i)).re) := by
  intro z hz _
  have hs := sin_nonneg_of_nonneg_of_le_pi h.2.1
    (by linarith only [h.2.2.1,h.2.2.2,two_le_pi])
  have he : z ≠ arcCenter s t := fun e => hz.not_ge
    (neg_nonpos.mpr (by rw [e,arcCenter]; exact mul_nonneg h.1.le hs))
  have hc := h.cos_add (right_mem_Icc.mpr h.beta.1.le)
  filter_upwards [ae_avoid_circle (r := s) he,
    ae_avoid_line z (-sin (t+β)) (cos (t+β)) (s*(1-cos β)) (.inr hc.ne')]
    with v hv hw i hi hx hy
  exact (h.edge_location hx.le hy).elim (hv i hi) (hw i hi)

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
