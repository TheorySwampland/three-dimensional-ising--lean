module

public import UniqueCFT.Geometry.Pulse.Short.Minorant
public import UniqueCFT.Geometry.Pulse.Short.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compact Lipschitz approximation of a signed profile without
enlarging its absolute value anywhere. The horizontal shear in a
platform frame contributes only a linear tail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Filter Set
open scoped Topology

variable {a L ρ s x : ℝ} {i : Rails a L} {f g : Profile}

private theorem linear_tail (a : ℝ) {b : Profile} {M : ℝ} (hb : ∀ x, |b x| ≤ M) :
    Subquadratic (fun x => b x - a*x) := by
  intro ε hε
  obtain ⟨R,hR⟩ := Subquadratic.of_bounded hb (ε/2) (half_pos hε)
  refine ⟨max R (|a|/(ε/2)), fun x hx => ?_⟩
  have h₁ := hR x ((le_max_left _ _).trans hx)
  have h₂ := (div_le_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans hx)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg x)
  rw [mul_right_comm _ (ε/2) |x|, ← sq, sq_abs] at h₃
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [h₁,h₃,hε]

theorem platform_growth (p : Platform i 128 ρ s x) : Subquadratic p.h := by
  obtain ⟨M,hM⟩ := p.bounded
  let c := i.g x + s/(4*128)
  let b y := (ρ/s) * (p.roof (y+x) - c)
  have hb : ∀ y, |b y| ≤ |ρ/s| * (M+|c|) := by
    intro y
    unfold b
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hM _) le_rfl)) (abs_nonneg _)
  have he : p.h = fun y => b y - ((ρ/s) * (2*p.B))*y := by
    funext y
    unfold Platform.h b c
    ring
  rw [he]
  exact linear_tail _ hb

theorem regular_below (hc : Continuous f) (hs : Subquadratic f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Regular g ∧ (∀ y, |g y| ≤ |f y|) ∧
      ∀ y, |g y - f y| ≤ ε*(1+y^2) := by
  obtain ⟨u, hu, hu', h₁⟩ := minorant (continuous_const.max hc) hs.positive
    (fun _ => le_max_left _ _) hε
  obtain ⟨v, hv, hv', h₂⟩ := minorant (continuous_const.max hc.neg) hs.neg.positive
    (fun _ => le_max_left _ _) hε
  refine ⟨u + -v,(regular_roof hu).add (regular_roof hv).neg,?_⟩
  have hm (y : ℝ) :
      |(u + -v) y| ≤ |f y| ∧ |(u + -v) y - f y| ≤ ε*(1+y^2) := by
    have hl : u y ≤ max 0 (f y) := hu' y
    have hr : v y ≤ max 0 (-f y) := hv' y
    have h₃ : max 0 (f y) - u y ≤ ε*(1+y^2) := h₁ y
    have h₄ : max 0 (-f y) - v y ≤ ε*(1+y^2) := h₂ y
    simp only [Pi.add_apply,Pi.neg_apply]
    rcases le_total 0 (f y) with hy | hy
    · rw [max_eq_right hy] at hl h₃
      rw [max_eq_left (neg_nonpos.mpr hy)] at hr
      rw [hr.antisymm (hv.nonneg y),neg_zero,add_zero,abs_of_nonneg hy,
        abs_of_nonneg (hu.nonneg y),abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
      exact ⟨hl,h₃⟩
    rw [max_eq_left hy] at hl
    rw [max_eq_right (neg_nonneg.mpr hy)] at hr h₄
    rw [hl.antisymm (hu.nonneg y),zero_add,abs_neg,abs_of_nonneg (hv.nonneg y),
      abs_of_nonpos hy, abs_of_nonneg (show 0 ≤ -v y - f y by linarith only [hr])]
    exact ⟨hr, by linarith only [h₄]⟩
  exact ⟨fun y => (hm y).1,fun y => (hm y).2⟩

end UniqueCFT.Entropy.Pressure.Budget
end
