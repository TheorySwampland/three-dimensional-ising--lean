module

public import UniqueCFT.Geometry.Polygon.RadialTurn
public import UniqueCFT.Geometry.Polygon.Frontier
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict support inequalities characterize the open rounded
polygon, including the two joining normals at each arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {q r : ℝ} {z : ℂ}

theorem angular_cover (hn : 2 ≤ n) (d : ℂ) :
    ∃ (k : Fin (2*n)) (θ : ℝ), θ ∈ Ico 0 (turn n) ∧
      ∀ w : ℂ, ⟪d,w⟫ = ‖d‖ * support (θ + k.val * turn n) w := by
  let β := π/2 - d.arg
  have ha : -(π/2) ≤ β := by unfold β; linarith only [Complex.arg_le_pi d]
  have hb : β < 2*π := by unfold β; linarith only [Complex.neg_pi_lt_arg d, pi_pos]
  have hx : ‖d‖ * sin β = d.re := by
    rw [show β = π/2 - d.arg from rfl, sin_pi_div_two_sub, Complex.norm_mul_cos_arg]
  have hy : ‖d‖ * cos β = d.im := by
    rw [show β = π/2 - d.arg from rfl, cos_pi_div_two_sub, Complex.norm_mul_sin_arg]
  obtain ⟨a,ha',hx',hy'⟩ : ∃ a : ℝ, a ∈ Ico 0 (2*π) ∧ ‖d‖ * sin a = d.re ∧
      ‖d‖ * cos a = d.im := by
    rcases le_or_gt 0 β with h|h
    · exact ⟨β,⟨h,hb⟩,hx,hy⟩
    refine ⟨β+2*π,⟨by linarith only [ha,pi_pos],by linarith only [h]⟩,?_,?_⟩
    · rwa [sin_add_two_pi]
    · rwa [cos_add_two_pi]
  have hp := (turn_half hn).1
  have he : (↑(2*n) : ℝ) * turn n = 2*π := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,turn_mul (show 0 < n by omega)]
  let k : Fin (2*n) := ⟨⌊a / turn n⌋₊,
    (Nat.floor_lt (div_nonneg ha'.1 hp.le)).mpr ((div_lt_iff₀ hp).mpr (ha'.2.trans_eq he.symm))⟩
  have hl : (k.val : ℝ) * turn n ≤ a := (le_div_iff₀ hp).mp
    (Nat.floor_le (div_nonneg ha'.1 hp.le))
  have hu : a < ((k.val : ℝ) + 1) * turn n :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨k, a - k.val * turn n,⟨sub_nonneg.mpr hl,by linarith only [hu]⟩,?_⟩
  intro w
  rw [sub_add_cancel,support_apply,Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [congrArg (fun t => t * w.re) hx',congrArg (fun t => t * w.im) hy']

theorem centered_separate (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q)
    (hz : z ∉ centered n q r) :
    ∃ (k : Fin (2*n)) (θ : ℝ), θ ∈ Ico 0 (turn n) ∧
      ∀ w ∈ centered n q r,
        support (θ + k.val * turn n) w < support (θ + k.val * turn n) z := by
  let v := radialVertex n q r
  let l := side n q r
  obtain ⟨c,hc,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0,core_zero (show 0 < n by omega) (side_nonneg hn hq)⟩
    (compact_core n l).isComplete (convex_core n l) (z-v)
  let d := z-v-c
  have ht : r ≤ ‖d‖ := le_of_not_gt (fun h =>
    hz (mem_rounded.mpr ⟨c,hc,by rwa [dist_eq_norm]⟩))
  have hp := hr.trans_le ht
  have hm := (norm_eq_iInf_iff_real_inner_le_zero (convex_core n l) hc).mp he
  obtain ⟨k,θ,hθ,hk⟩ := angular_cover hn d
  refine ⟨k,θ,hθ,?_⟩
  intro w hw
  obtain ⟨u,hu,hd⟩ := mem_rounded.mp (show w-v ∈ rounded n l r from hw)
  rw [dist_eq_norm] at hd
  have hu' : ⟪d,u-c⟫ ≤ 0 := hm u hu
  have hv : ⟪d,d⟫ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [hk,map_sub] at hu'
  rw [hk] at hv
  have h₁ := nonpos_of_mul_nonpos_right hu' hp
  have h₂ := mul_left_cancel₀ hp.ne' (hv.trans (sq ‖d‖))
  change support _ (z-v-c) = _ at h₂
  rw [map_sub,map_sub] at h₂
  have h₃ := (support_le (θ + k.val * turn n) (w-v-u)).trans_lt hd
  rw [map_sub,map_sub] at h₃
  linarith only [h₁,h₂,h₃,ht]

theorem centered_iff_support (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q) :
    z ∈ centered n q r ↔
      ∀ (k : Fin (2*n)) (θ : ℝ), θ ∈ Icc 0 (turn n) →
        support (θ + k.val * turn n) z < support θ (radialVertex n q r) + r := by
  refine ⟨fun hz k _ hθ => centered_support hn hθ hz k.val, ?_⟩
  intro h
  by_contra hz
  obtain ⟨k,θ,hθ,hk⟩ := centered_separate hn hr hq hz
  let a := θ + k.val * turn n
  let v := radialVertex n q r
  let u := max 0 (support a z - support θ v)
  have h₀ : 0 ≤ u := le_max_left _ _
  have hu : u < r := max_lt hr (sub_lt_iff_lt_add'.mpr (h k θ (Ico_subset_Icc_self hθ)))
  let b := asComplex (u • normal θ)
  have hb : ‖b‖ = u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) h₀, Complex.sq_norm]
    change square (u • normal θ) = u^2
    rw [square_smul,square_normal,mul_one]
  have hw : v + b ∈ centered n q r := by
    change v + b - v ∈ rounded n _ r
    rw [add_sub_cancel_left]
    apply ball_subset (show 0 < n by omega) (side_nonneg hn hq)
    rwa [mem_ball,dist_zero_right,hb]
  have ht := hk _ ((mem_centered_turn hn _ _ _ k.val).mpr hw)
  rw [support_turn, map_add, show support θ b = u from support_normal u θ] at ht
  exact (sub_le_iff_le_add'.mp (le_max_right 0 (support a z - support θ v))).not_gt ht

end UniqueCFT.Geometry.Polygon
end
