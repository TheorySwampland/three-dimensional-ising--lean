module

public import UniqueCFT.Conformal.Pressure.Upper.Cross
public import UniqueCFT.Conformal.Pressure.Cost.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Estimate the crossing in the heat coordinate. One side needs only
the elementary contraction inequality. The other side is measured at
the original state, using a free positive coefficient which is sent
to zero after taking the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm UniqueCFT.Modular.Borchers
open Geometry.Wedge Diamond.Domain Complex ClosedSubmodule
open scoped InnerProductSpace ComplexConjugate Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)}

private theorem defect_at {B : H →L[ℂ] H} (h : ∀ v, ‖B v‖ ≤ ‖v‖) (x y : H)
    {d : ℝ} (hd : 0 < d) :
    ‖y‖ ^ 2 - ‖B y‖ ^ 2 ≤ (1+d) * (‖x‖ ^ 2 - ‖B x‖ ^ 2) +
      (1+d⁻¹) * ‖y-x‖ ^ 2 := by
  have hp : 0 ≤ 1 + d := by positivity
  have ha := pow_le_pow_left₀ (norm_nonneg _) (h (y - (1+d) • x)) 2
  rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul, Complex.coe_smul,
    norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg hp] at ha
  have hb := sq_nonneg ‖B y - B x‖
  rw [norm_sub_sq_real] at hb
  rw [norm_sub_sq_real]
  field_simp
  linarith only [ha, mul_nonneg hp hb]

omit [InnerProductSpace ℂ H] in
private theorem square_between (x y z : H) :
    ‖x-y‖ ^ 2 ≤ 2 * (‖x-z‖ ^ 2 + ‖y-z‖ ^ 2) := by
  have he : ‖x-y‖ ≤ ‖x-z‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm, norm_sub_rev z y] using dist_triangle x z y
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖x-z‖ - ‖y-z‖)]

private theorem heat_overlap (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (ψ a b : H) {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    ‖a‖^2 + ‖b‖^2 - 2 * (⟪a, heat A u b⟫_ℂ).re ≤
      2 * (1+d) * loss A ψ u + (3 + d⁻¹) * (‖a-ψ‖^2 + ‖b-ψ‖^2) := by
  have hv := div_nonneg hu zero_le_two
  have he := loss_double h ψ hv
  rw [add_halves] at he
  have hh : ∀ x, ‖heat A (u/2) x‖ ≤ ‖x‖ := heat_contract hv
  have ha := defect_at hh ψ a hd
  have hb := defect_at hh ψ b hd
  have hc := (pow_le_pow_left₀ (norm_nonneg _) (hh (a-b)) 2).trans (square_between a b ψ)
  rw [map_sub, norm_sub_sq (𝕜 := ℂ)] at hc
  have hi : ⟪a, heat A u b⟫_ℂ = ⟪heat A (u/2) a, heat A (u/2) b⟫_ℂ := by
    rw [← heat_inner h hv, ← heat_add h hv hv, add_halves]
  rw [hi, he]
  change ‖heat A (u/2) a‖^2 - 2 * (⟪heat A (u/2) a,heat A (u/2) b⟫_ℂ).re + _ ≤ _ at hc
  linarith only [ha,hb,hc]

variable [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H} {s : ℝ}

namespace RelativeOrbit

variable (o : RelativeOrbit M Ω ψ)

def delta (z : ℂ) := 1 - ‖power o.S o.x z‖ ^ 2

def error (z : ℂ) := ‖power o.S o.x z - o.x‖ ^ 2

theorem delta_nonneg {z : ℂ} (hz : z ∈ strip) : 0 ≤ o.delta z := by
  obtain ⟨_,hg,hy⟩ := o.graph
  exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ((power_le hg hz).trans (max_le o.norm.le hy)))

theorem error_le (z : ℂ) : ‖o.analytic z - ψ‖ ^ 2 ≤ o.error z := by
  have he := o.contraction (power o.S o.x z - o.x)
  rw [map_sub,o.initial] at he
  exact pow_le_pow_left₀ (norm_nonneg _) he _

theorem delta_le (z : ℂ) : o.delta z ≤ 1 - ‖o.analytic z‖ ^ 2 :=
  sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (o.contraction _) _) _

theorem projection_le (hp : ‖ψ‖ = 1) (z : ℂ) :
    1 - ‖o.analytic z‖ ^ 2 ≤ o.delta z + 2 * o.error z := by
  let v := power o.S o.x z
  have h := pow_le_pow_left₀ (norm_nonneg _) (o.contraction (o.x + (o.x - v))) 2
  have he : ‖o.J v‖^2 + ‖o.J (o.x + (o.x-v))‖^2 =
      2 * (‖ψ‖^2 + ‖ψ - o.J v‖^2) := by
    rw [map_add, map_sub, o.initial, add_comm (‖o.J v‖^2)]
    simpa only [sub_sub_cancel, two_mul, mul_add] using
      parallelogram_law_with_norm ℂ ψ (ψ - o.J v)
  have hh := parallelogram_law_with_norm ℂ o.x (o.x - v)
  rw [sub_sub_cancel, o.norm, norm_sub_rev o.x v] at hh
  rw [hp] at he
  change 1 - ‖o.J v‖^2 ≤ 1 - ‖v‖^2 + 2 * ‖v - o.x‖^2
  linarith only [h,he,hh,sq_nonneg ‖ψ - o.J v‖]

end RelativeOrbit

variable {m : RelativeOrbit M Ω ψ} {m' : RelativeOrbit M.commutant Ω ψ}
    {n : RelativeOrbit N Ω ψ} {n' : RelativeOrbit N.commutant Ω ψ}

theorem Crosses.estimate (h : Crosses U s m m' n n')
    (hu : ∀ t : ℝ, ∀ x, A.act t x = U t x) (hs : 0 < s) (hp : ‖ψ‖ = 1)
    {z : ℂ} (hz : z ∈ interior) {u : ℝ} (ht : 0 ≤ u)
    (he : (exp z - 1) * s = vertical u) {d : ℝ} (hd : 0 < d) :
    m.delta (-conj z) + n'.delta z ≤
      m'.delta (-conj z) + n.delta z + 2 * (1+d) * loss A ψ u +
      (5 + d⁻¹) * (m'.error (-conj z) + n.error z) := by
  let w := -conj z
  have hc := h.analytic hu hs hz
  rw [he] at hc
  have h₀ := sq_nonneg ‖m.analytic w - n'.analytic z‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h₀
  change 0 ≤ ‖m.analytic w‖^2 - 2*(⟪m.analytic (-conj z),n'.analytic z⟫_ℂ).re + _ at h₀
  rw [hc] at h₀
  have h₁ := heat_overlap hu ψ (m'.analytic w) (n.analytic z) ht hd
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (m'.error_le w) (n.error_le z))
    (show 0 ≤ 3 + d⁻¹ by positivity)
  change 0 ≤ ‖m.analytic w‖^2 - 2*(⟪m'.analytic w,heat A u (n.analytic z)⟫_ℂ).re + _ at h₀
  linarith only [m.delta_le w, n'.delta_le z, h₀, h₁, h₂, m'.projection_le hp w, n.projection_le hp z]

omit [CompleteSpace H] in
private theorem heat_reverse (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (ψ a b : H) {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    2 * loss A ψ u ≤
      (1+d) * (‖a‖^2 + ‖b‖^2 - 2 * (⟪a, heat A u b⟫_ℂ).re) +
      (1 + d⁻¹) * (‖a-ψ‖^2 + ‖b-ψ‖^2) := by
  have hv := div_nonneg hu zero_le_two
  have he := loss_double h ψ hv
  rw [add_halves] at he
  have hh : ∀ x, ‖heat A (u/2) x‖ ≤ ‖x‖ := heat_contract hv
  have ha := defect_at hh a ψ hd
  have hb := defect_at hh b ψ hd
  rw [norm_sub_rev ψ] at ha hb
  have hc := sq_nonneg ‖heat A (u/2) a - heat A (u/2) b‖
  rw [norm_sub_sq (𝕜 := ℂ)] at hc
  have hi : ⟪a, heat A u b⟫_ℂ = ⟪heat A (u/2) a, heat A (u/2) b⟫_ℂ := by
    rw [← heat_inner h hv, ← heat_add h hv hv, add_halves]
  rw [hi, he]
  change 0 ≤ ‖heat A (u/2) a‖^2 - 2 * (⟪heat A (u/2) a,heat A (u/2) b⟫_ℂ).re + _ at hc
  linarith only [ha,hb,mul_nonneg (show 0 ≤ 1+d by positivity) hc]

theorem Crosses.reverse_estimate (h : Crosses U s m m' n n')
    (hu : ∀ t : ℝ, ∀ x, A.act t x = U t x) (hs : 0 < s) (hp : ‖ψ‖ = 1)
    {z : ℂ} (hz : z ∈ interior) {u : ℝ} (ht : 0 ≤ u)
    (he : (exp z - 1) * s = Diamond.Domain.vertical u) {d : ℝ} (hd : 0 < d) :
    (1+d) * (m'.delta (-conj z) + n.delta z) + 2 * loss A ψ u ≤
      (1+d) * (m.delta (-conj z) + n'.delta z +
        4 * (m.error (-conj z) + n'.error z)) +
      (1+d⁻¹) * (m'.error (-conj z) + n.error z) := by
  let w := -conj z
  have hc := h.analytic hu hs hz
  rw [he] at hc
  have h₀ := (square_between (m.analytic w) (n'.analytic z) ψ).trans
    (mul_le_mul_of_nonneg_left (add_le_add (m.error_le w) (n'.error_le z)) zero_le_two)
  rw [norm_sub_sq (𝕜 := ℂ)] at h₀
  change ‖m.analytic w‖^2 - 2*(⟪m.analytic (-conj z),n'.analytic z⟫_ℂ).re + _ ≤ _ at h₀
  rw [hc] at h₀
  change ‖m.analytic w‖^2 - 2*(⟪m'.analytic w,heat A u (n.analytic z)⟫_ℂ).re + _ ≤ _ at h₀
  have h₁ := heat_reverse hu ψ (m'.analytic w) (n.analytic z) ht hd
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (m'.error_le w) (n.error_le z))
    (show 0 ≤ 1 + d⁻¹ by positivity)
  have h₃ : m'.delta w + n.delta z +
      (‖m'.analytic w‖^2 + ‖n.analytic z‖^2 -
        2 * (⟪m'.analytic w, heat A u (n.analytic z)⟫_ℂ).re) ≤
      m.delta w + n'.delta z + 4 * (m.error w + n'.error z) := by
    linarith only [m.projection_le hp w, n'.projection_le hp z, h₀, m'.delta_le w, n.delta_le z]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 + d by positivity)]

end UniqueCFT.Entropy.Pressure
end
