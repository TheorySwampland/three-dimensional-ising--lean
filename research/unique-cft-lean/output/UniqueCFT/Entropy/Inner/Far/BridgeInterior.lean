module

public import UniqueCFT.Entropy.Inner.Far.BridgeFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit tests for membership on the inner side of each end of
a cut. Near the top use the round cap, then use the shallow tangent
rays. At the bottom use the upper quadratic bound for the floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Real Metric

variable {g : Column} {r p : ℝ} {z : ℂ} {i : Bool}

namespace Valid

variable (h : g.Valid)
include h

theorem mem_bump (hp : 0 ≤ p) :
    z ∈ g.bump r p i ↔
      g.u i z^2 + g.v r i true z^2 < 2*(6*g.ρ+p)*g.v r i true z := by
  have ht : 0 < 6*g.ρ+p := by linarith only [h.depth_pos,hp]
  rw [bump,mem_ball,← sq_lt_sq₀ dist_nonneg ht.le,dist_eq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,u,sq_abs]
  simp only [v,level,↓reduceIte]
  constructor <;> intro hx <;> linarith only [hx]

theorem cap_top (hu : g.u i z^2 + g.v r i true z^2 < 12*g.ρ*g.v r i true z) :
    z ∈ g.top r 0 := by
  have hi : z ∈ g.bump r 0 i := (h.mem_bump le_rfl).mpr (by linarith only [hu])
  cases i
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi

theorem deep_top (hr : r ∈ Icc g.N (2*g.N))
    (hu : 3*g.ρ + g.β*g.u i z < g.v r i true z) : z ∈ g.top r 0 := by
  refine Or.inl (Or.inl (h.shifted_iff.mpr fun θ hθ => ?_))
  have hs := (h.height_line hr i hθ)
  have hxy := mul_le_mul
    (show (-z.re) - g.anchor i ≤ g.u i z from le_abs_self _) (h.tangent_le hθ)
    (h.tangent_nonneg hθ) (g.u_nonneg i z)
  rw [rayLine] at hs ⊢
  change 3*g.ρ + g.β*g.u i z < g.height r i + 3*g.ρ-z.im at hu
  linarith only [hs,hxy,hu]

theorem inside_top (hr : r ∈ Icc g.N (2*g.N))
    (hx : g.u i z ≤ 11*g.v r i true z/10)
    (hy : 0 < g.v r i true z) : z ∈ g.top r 0 := by
  rcases le_total (g.v r i true z) (5*g.ρ) with hd|hd
  · apply h.cap_top (i := i)
    have hs := pow_le_pow_left₀ (g.u_nonneg i z) hx 2
    linarith only [hs,mul_le_mul_of_nonneg_left hd hy.le,mul_pos h.depth_pos hy]
  · apply h.deep_top hr (i := i)
    have hh := mul_le_mul hx h.aperture.2 h.aperture.1.le
      (by linarith only [hy] : 0 ≤ 11*g.v r i true z/10)
    linarith only [hh,hd,h.depth_pos]

theorem clear_bottom (hφ : g.φ = g.floorCurve)
    (hu : g.u i z^2 < 4*g.N*g.v r i false z) : z ∉ g.bottom r := by
  have he := (h.floor_le hφ i z).trans_lt
    ((div_lt_iff₀' (mul_pos (by norm_num) h.scale)).mpr hu)
  change g.φ (-z.re) < z.im - -r/3 at he
  exact not_le.mpr (by linarith only [he] : -r/3 + g.φ (-z.re) < z.im)

theorem inside_bottom (hφ : g.φ = g.floorCurve) (hx : g.u i z ≤ 11*g.v r i false z/10)
    (hy : 0 < g.v r i false z) (hd : g.v r i false z ≤ g.N) : z ∉ g.bottom r := by
  apply h.clear_bottom hφ (i := i)
  have hs := pow_le_pow_left₀ (g.u_nonneg i z) hx 2
  linarith only [hs,mul_le_mul_of_nonneg_left hd hy.le,mul_pos h.scale hy]

theorem bridge_inside (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (ht : 0 < g.v r i true z) (hb : 0 < g.v r i false z)
    (hx : g.u i z ≤ 11*min (g.v r i true z) (g.v r i false z)/10) : z ∈ g.B r := by
  have hu : g.u i z ≤ 11*g.v r i true z/10 := by
    linarith only [hx,min_le_left (g.v r i true z) (g.v r i false z)]
  have hl : g.u i z ≤ 11*g.v r i false z/10 := by
    linarith only [hx,min_le_right (g.v r i true z) (g.v r i false z)]
  have he := (h.v_total hr i z).2
  exact ⟨⟨h.bridge_box hr (by linarith only [hu,h.scale,he,hb] : g.u i z ≤ 2*g.N) ht.le hb.le,
    h.inside_top hr hu ht⟩,h.inside_bottom hφ hl hb (by linarith only [he,ht])⟩

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
