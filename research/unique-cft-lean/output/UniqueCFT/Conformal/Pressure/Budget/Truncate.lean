module

public import UniqueCFT.Conformal.Pressure.Budget.Minorant
public import UniqueCFT.Conformal.Pressure.Budget.Window
import Mathlib.Tactic.Linarith

/-! A common remote region for all compact approximations of a
platform. Neither a uniform support radius nor a uniform Lipschitz
constant is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Filter Set
open scoped Topology

variable {a L ρ s x : ℝ} {i : Rails a L} {f g : Profile}

theorem remote_of_bound (p : Platform i 128 ρ s x) (hg : Short.Regular g)
    (hb : ∀ y, |g y| ≤ |p.h y|) : Remote (W ρ) g := by
  have hr := p.room.width
  have hw := W_pos hr
  have hc := p.room.constant
  have hi : ∀ y, |y| ≤ Short.width 128 * ρ → g y = 0 := by
    intro y hy
    have h := hb y
    rw [p.h_zero hy, abs_zero] at h
    exact abs_nonpos_iff.mp h
  refine ⟨hg, hw, ?_, ?_⟩
  · intro y hy
    apply hi
    have ht := mul_le_mul_of_nonneg_right (depth_width hc) hr.le
    rw [← W_depth] at ht
    linarith only [ht,hy,hw]
  intro z hz hv y hy
  have he := le_of_not_ge (fun h => hy (hi y h))
  have hx : |z.re| ≤ platformDepth 128 * ρ := by rw [← W_depth]; linarith only [hz,hw]
  have ht : |z.im| ≤ platformDepth 128 * ρ := by rw [← W_depth]; linarith only [hv,hw]
  have hm := (mul_le_mul ht ((hb y).trans (p.h_bound y)) (abs_nonneg _)
    ((abs_nonneg _).trans ht)).trans_lt (rectangle_clear hc hr he hx)
  rw [← abs_mul] at hm
  simp only [spacelike,plane,sub_zero]
  linarith only [(le_abs_self _).trans_lt hm,sq_nonneg z.im]

theorem truncate_platform (p : Platform i 128 ρ s x) :
    Subquadratic p.h ∧ ∃ g : ℕ → Profile, (∀ n, Remote (W ρ) (g n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |g n y - p.h y| ≤ ε*(1+y^2) := by
  have hs := platform_growth p
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg hb he using fun n => regular_below p.h_continuous hs (hd n)
  refine ⟨hs,g,fun n => remote_of_bound p (hg n) (hb n),?_⟩
  intro ε hε
  filter_upwards [ht.eventually_le_const hε] with n hn
  exact fun y => (he n y).trans (mul_le_mul_of_nonneg_right hn (by positivity))

end UniqueCFT.Entropy.Pressure.Budget
end
