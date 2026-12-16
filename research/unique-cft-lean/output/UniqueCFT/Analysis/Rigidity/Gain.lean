module

public import UniqueCFT.Analysis.Rigidity.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative increase for an inexact step of the map. A small
coefficient from the chord estimate is absorbed by positivity of the
one-form on the displacement. The remaining error is quadratic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {H : E → ℝ} {f : E → E} {ω : Form E} {C : ℝ}

private theorem error_bound {κ d v u : ℝ} (hκ : 0 < κ)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hu : 0 ≤ u) (hb : d ≤ v+u) :
    κ/24*(v+2*d)*d ≤ κ/4*v^2 + κ/4*u^2 := by
  have hr : (v+2*d)*d ≤ (v+2*(v+u))*(v+u) :=
    mul_le_mul (by linarith only [hb]) hb hd (by positivity)
  have ht : (v+2*d)*d ≤ 6*(v^2+u^2) := by
    linarith only [hr,sq_nonneg (v-u),sq_nonneg v,sq_nonneg u]
  linarith only [mul_le_mul_of_nonneg_left ht hκ.le]

private theorem young {κ K v u : ℝ} (hκ : 0 < κ) :
    K*v*u ≤ κ/4*v^2 + K^2/κ*u^2 := by
  apply le_of_mul_le_mul_left _ hκ
  rw [mul_add,← mul_assoc κ (K^2/κ),mul_div_cancel₀ _ hκ.ne']
  linarith only [sq_nonneg (κ*v-2*K*u)]

theorem Primitive.gain_of_small (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) {K κ : ℝ} (hsmall : SmallPair f ω (κ/24))
    (hκ : 0 < κ) (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x)) :
    ∀ᶠ z : E × E in 𝓝 (0,0),
      κ/2*‖f z.1‖^2 - (κ/4+K^2/κ)*‖z.2-z.1-f z.1‖^2 ≤ H z.2-H z.1 := by
  obtain ⟨r,hr,hq⟩ := h.near_of_small hs (show 0 < κ/24 by positivity) hsmall
  have ht : Tendsto Prod.fst (𝓝 ((0:E),(0:E))) (𝓝 (0:E)) := continuous_fst.tendsto _
  filter_upwards [ball_mem_nhds ((0:E),(0:E)) hr,ht.eventually hb,ht.eventually hp]
    with ⟨x,y⟩ hxy hb' hp'
  rw [← ball_prod_same] at hxy
  have he := (abs_le.mp (hq x hxy.1 y hxy.2)).1
  have hu : |ω x (y-x-f x)| ≤ K*‖f x‖*‖y-x-f x‖ := by
    rw [← Real.norm_eq_abs]
    exact ((ω x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  have hd : ‖y-x‖ ≤ ‖f x‖+‖y-x-f x‖ := sub_le_iff_le_add'.mp (norm_sub_norm_le (y-x) (f x))
  have ha := error_bound hκ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hd
  have hy := (abs_le.mp (hu.trans (young hκ))).1
  rw [map_sub (ω x) (y-x) (f x)] at hy
  change κ*‖f x‖^2 ≤ ω x (f x) at hp'
  change κ/2*‖f x‖^2 - (κ/4+K^2/κ)*‖y-x-f x‖^2 ≤ H y-H x
  linarith only [he,hp',ha,hy]

theorem Primitive.gain (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    {K κ : ℝ} (hκ : 0 < κ) (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x)) :
    ∀ᶠ z : E × E in 𝓝 (0,0),
      κ/2*‖f z.1‖^2 - (κ/4+K^2/κ)*‖z.2-z.1-f z.1‖^2 ≤ H z.2-H z.1 := by
  exact h.gain_of_small hs (smallPair_of_flat hf hw (show 0 < κ/24 by positivity)) hκ hb hp

end UniqueCFT.Rigidity
end
