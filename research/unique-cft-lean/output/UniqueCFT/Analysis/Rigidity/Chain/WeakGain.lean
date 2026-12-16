module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakChord
public import UniqueCFT.Analysis.Rigidity.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single uniformly accurate primitive suffices for the gain
inequality. The chosen tolerance depends on the coercivity constant,
independently of the radius on which the primitive was found. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.WeakPrimitive

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {H : E → ℝ} {f : E → E} {ω : Form E} {C κ K : ℝ}

theorem near_of_small (h : WeakPrimitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) {η : ℝ} (hη : 0 < η)
    (hsmall : SmallPair f ω η) (hC : 2*C ≤ η) :
    ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
      |H y-H x-ω x (y-x)| ≤ η*(‖f x‖+2*‖y-x‖)*‖y-x‖ := by
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  rw [← ball_prod_same] at hb
  obtain ⟨R',hR',hs'⟩ := Metric.mem_nhds_iff.mp hs
  let r := min R R'
  have hrR : r ≤ R := min_le_left _ _
  have hrR' : r ≤ R' := min_le_right _ _
  refine ⟨r,lt_min hR hR',fun x hx y hy => ?_⟩
  refine (h.chord (V := ‖f x‖+‖y-x‖) (M := η*‖y-x‖) (by positivity) ?_).trans ?_
  · intro t ht
    let z := x+t • (y-x)
    have hz : z ∈ ball (0:E) r := (convex_ball _ _).add_smul_sub_mem hx hy ht
    have hd : ‖z-x‖ ≤ ‖y-x‖ := by
      rw [show z-x = t • (y-x) from add_sub_cancel_left x _,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hp := hb (z,x) ⟨ball_subset_ball hrR hz,ball_subset_ball hrR hx⟩
    exact ⟨hs' (ball_subset_ball hrR' hz),
      sub_le_iff_le_add'.mp ((norm_sub_norm_le (f z) (f x)).trans (hp.1.trans hd)),
      hp.2.trans (mul_le_mul_of_nonneg_left hd hη.le)⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hC (add_nonneg (norm_nonneg (f x)) (norm_nonneg (y-x)))]

private theorem pay {d v u : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hb : d ≤ v+u) :
    κ/24*(v+2*d)*d + K*v*u ≤ κ/2*v^2+(κ/4+K^2/κ)*u^2 := by
  have hr : (v+2*d)*d ≤ (v+2*(v+u))*(v+u) :=
    mul_le_mul (by linarith only [hb]) hb hd (by positivity)
  have ht : (v+2*d)*d ≤ 6*(v^2+u^2) := by
    linarith only [hr,sq_nonneg (v-u),sq_nonneg v,sq_nonneg u]
  have hq : K*v*u ≤ κ/4*v^2+K^2/κ*u^2 := by
    apply le_of_mul_le_mul_left _ hκ
    rw [mul_add,← mul_assoc κ (K^2/κ),mul_div_cancel₀ _ hκ.ne']
    linarith only [sq_nonneg (κ*v-2*K*u)]
  linarith only [hq,mul_le_mul_of_nonneg_left ht hκ.le]

theorem gain_of_small (h : WeakPrimitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hsmall : SmallPair f ω (κ/24))
    (hκ : 0 < κ) (hC : C ≤ κ/192)
    (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x)) :
    ∀ᶠ z : E × E in 𝓝 (0,0),
      κ/2*‖f z.1‖^2 - (κ/4+K^2/κ)*‖z.2-z.1-f z.1‖^2 ≤ H z.2-H z.1 := by
  obtain ⟨r,hr,hq⟩ := h.near_of_small hs (show 0 < κ/24 by positivity) hsmall
    (by linarith only [hC,hκ])
  have ht : Tendsto Prod.fst (𝓝 ((0:E),(0:E))) (𝓝 (0:E)) := continuous_fst.tendsto _
  filter_upwards [ball_mem_nhds ((0:E),(0:E)) hr,ht.eventually hb,ht.eventually hp]
    with ⟨x,y⟩ hxy hb' hp'
  rw [← ball_prod_same] at hxy
  have he := (abs_le.mp (hq x hxy.1 y hxy.2)).1
  have hu : |ω x (y-x-f x)| ≤ K*‖f x‖*‖y-x-f x‖ := by
    rw [← Real.norm_eq_abs]
    exact ((ω x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  have hd : ‖y-x‖ ≤ ‖f x‖+‖y-x-f x‖ := sub_le_iff_le_add'.mp (norm_sub_norm_le (y-x) (f x))
  have ha := pay (K := K) hκ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hd
  rw [map_sub (ω x) (y-x) (f x)] at hu
  change κ*‖f x‖^2 ≤ ω x (f x) at hp'
  change κ/2*‖f x‖^2 - (κ/4+K^2/κ)*‖y-x-f x‖^2 ≤ H y-H x
  linarith only [he,hp',ha,(abs_le.mp hu).1]

end UniqueCFT.Rigidity.WeakPrimitive
end
