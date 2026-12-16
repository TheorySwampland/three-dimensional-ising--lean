module

public import UniqueCFT.Analysis.Rigidity.Center
public import UniqueCFT.Analysis.Rigidity.Gain
public import UniqueCFT.Analysis.Rigidity.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Construction of the center estimate. Only the ordinary descent of
the residual enters the power bound. No analyticity or differentiability
of the constructed potential is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {H : E → ℝ} {f : E → E} {ω : Form E} {C K κ : ℝ}

def Primitive.center (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    (hκ : 0 < κ) (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x))
    {α B : ℝ} (hα : 0 < α) (h₁ : α ≤ 1) (hB : 0 < B)
    (hz : ∀ᶠ x in 𝓝 (0:E), |H x| ≤ B*‖f x‖^(1+α)) : Center f where
  H := H
  p := (1+α)⁻¹
  a := κ/2
  b := B^((1+α)⁻¹)
  L := κ/4+K^2/κ
  half := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  lt_one := by rw [inv_lt_one₀ (by positivity)]; linarith
  pos := by positivity
  slope_pos := by positivity
  cost_pos := by positivity
  slope := by
    filter_upwards [hz] with x hx
    refine (Real.rpow_le_rpow (abs_nonneg _) hx (by positivity : 0 ≤ (1+α)⁻¹)).trans_eq ?_
    rw [Real.mul_rpow hB.le (by positivity),Real.rpow_rpow_inv (norm_nonneg _) (by positivity)]
  gain := h.gain hs hf hw hκ hb hp

variable [ProperSpace E]

theorem ControlledCone.hasCenter (q : ControlledCone S (fun x => ‖f x‖))
    (d : Descent (fun x => ‖f x‖)) (hs : S ∈ 𝓝 (0:E))
    (hz : f 0 = 0) (hc : ∀ᶠ x in 𝓝 (0:E), ContinuousAt f x)
    (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hb : ∀ x ∈ S, ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x))
    (ht : Circulation S (fun x => ‖f x‖) ω K) : Nonempty (Center f) := by
  obtain ⟨H,C,h⟩ := q.primitive hK (fun _ _ => norm_nonneg _) hb ht
  have he : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖ := Eventually.mono hs hb
  have hg := h.regular hs hf hw he
  have hu := d.charge (fun _ => norm_nonneg _) (by simp [hz]) (hc.mono fun _ hx => hx.norm)
    (Eventually.mono hs h.vanishes) hK hg
  exact ⟨h.center hs hf hw hκ he hp d.pos d.le_one
    (mul_pos (by positivity) d.cost) hu⟩

end UniqueCFT.Rigidity
end
