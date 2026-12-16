module

public import UniqueCFT.Entropy.Loop.Turn.Vertex
import Mathlib.Tactic.Linarith

/-! Active supports at the two ends of a chord bound its slope,
uniformly on the circular arc, the join and the continuing line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {s t β x y θ : ℝ}

theorem AtAngle.sine_le (h : AtAngle s t β) (hθ : θ ∈ Icc 0 β) :
    0 ≤ sin (t+θ) ∧ sin (t+θ) ≤ cos (t+θ) / 2 := by
  have hu : t+θ ∈ Icc (0:ℝ) (1/2) :=
    ⟨add_nonneg h.2.1 hθ.1,by linarith only [hθ.2,h.2.2.2]⟩
  refine ⟨Fillet.angle_sin hu,(sin_le hu.1).trans ?_⟩
  linarith only [hθ.2,h.2.2.2,Fillet.cos_lower hu]

theorem AtAngle.graph_slope (h : AtAngle s t β) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ graph s t β y - graph s t β x ∧ graph s t β y - graph s t β x ≤ (y-x)/2 := by
  obtain ⟨h₁,α,hα,ha⟩ := component_graph h hx
  obtain ⟨h₂,γ,hγ,hc⟩ := component_graph h (hx.trans hxy)
  have he := h₂ α hα
  have hf := h₁ γ hγ
  rw [component_eq] at ha he hf hc
  constructor
  · apply nonneg_of_mul_nonneg_right _ (h.cos_add hα)
    linarith only [ha,he,mul_nonneg (h.sine_le hα).1 (sub_nonneg.mpr hxy)]
  · apply le_of_mul_le_mul_left _ (h.cos_add hγ)
    linarith only [hf,hc,mul_le_mul_of_nonneg_right (h.sine_le hγ).2 (sub_nonneg.mpr hxy)]

theorem AtAngle.graph_mono (h : AtAngle s t β) : MonotoneOn (graph s t β) (Ici 0) :=
  fun _ hx _ _ he => sub_nonneg.mp (h.graph_slope hx he).1

theorem AtAngle.graph_lipschitz (h : AtAngle s t β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |graph s t β x - graph s t β y| ≤ |x-y|/2 := by
  rcases le_total x y with he|he
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonneg (h.graph_slope hx he).1]
    exact (h.graph_slope hx he).2
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (h.graph_slope hy he).1]
  exact (h.graph_slope hy he).2

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
