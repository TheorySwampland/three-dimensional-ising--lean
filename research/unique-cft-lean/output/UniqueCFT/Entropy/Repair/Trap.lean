module

public import UniqueCFT.Entropy.Repair.SignedArc
import Mathlib.Tactic.Linarith

/-! Both choices of the active signed radius at each interior contact
of the true four-arc patch meet the two-plate and two-disk test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Real Set Metric Sweep.Anchor

variable {g : Bend} {R r N a β : ℝ}

theorem trap₁ (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) (hβ : β ≤ a)
    (ht : g.T = N*(R+r)) (hg : g.Opening β) (hi : N*r ∈ g.interval) :
    g.Trap (g.T/128) (N*|r|) (g.localAt (N*|r|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₁ R r a) (angle (n₁ a)) r (-1)) ∧
    g.Trap (g.T/128) (N*|-R|) (g.localAt (N*|-R|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₁ R r a) (angle (n₁ a)) (-R) 1) := by
  have hp := patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  have h₁ : N*|r| ∈ g.interval := by rwa [abs_of_pos hr]
  have h₂ : N*|-R| ∈ g.interval := by
    rw [abs_neg,abs_of_pos hR,show N*R = g.T-N*r by rw [ht]; ring]
    exact g.opposite hi
  have he : g.T = N*|r| + N*|-R| := by rw [ht,abs_neg,abs_of_pos hr,abs_of_pos hR]; ring
  have hd : g.T ≤ 2*(chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).T := by
    linarith only [hp.radius,ht,hp.outer,hp.inner]
  rw [← hp.body_eq]
  have hA := (signed₀ hp ho).tail hn hβ h₁
  have hB := (signed₁ hp ho).head hn hβ h₂
  have hB' : Ready g (chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny) N (p₁ R r a) (angle (n₁ a)) (-R) (-(-1)) β := by
    rw [neg_neg]
    exact hB
  simpa only [neg_neg,anchored,p₁] using hA.traps hB' hg hd h₁ he hr (neg_lt_zero.mpr hR)

theorem trap₂ (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) (hβ : β ≤ a)
    (ht : g.T = N*(R+r)) (hg : g.Opening β) (hi : N*r ∈ g.interval) :
    g.Trap (g.T/128) (N*|r|) (g.localAt (N*|r|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₂ R r a) (angle (n₂ a)) r 1) ∧
    g.Trap (g.T/128) (N*|-R|) (g.localAt (N*|-R|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₂ R r a) (angle (n₂ a)) (-R) (-1)) := by
  have hp := patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  have h₁ : N*|r| ∈ g.interval := by rwa [abs_of_pos hr]
  have h₂ : N*|-R| ∈ g.interval := by
    rw [abs_neg,abs_of_pos hR,show N*R = g.T-N*r by rw [ht]; ring]
    exact g.opposite hi
  have he : g.T = N*|r| + N*|-R| := by rw [ht,abs_neg,abs_of_pos hr,abs_of_pos hR]; ring
  have hd : g.T ≤ 2*(chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).T := by
    linarith only [hp.radius,ht,hp.outer,hp.inner]
  rw [← hp.body_eq]
  have hA := (signed₂ hp ho).head hn hβ h₁
  have hB := (signed₁ hp ho).tail hn hβ h₂
  exact hA.traps hB hg hd h₁ he hr (neg_lt_zero.mpr hR)

theorem trap₃ (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) (hβ : β ≤ a)
    (ht : g.T = N*(R+r)) (hg : g.Opening β) (hi : N*r ∈ g.interval) :
    g.Trap (g.T/128) (N*|r|) (g.localAt (N*|r|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₃ R r a) (angle (n₃ a)) r (-1)) ∧
    g.Trap (g.T/128) (N*|-R|) (g.localAt (N*|-R|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₃ R r a) (angle (n₃ a)) (-R) 1) := by
  have hp := patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  have h₁ : N*|r| ∈ g.interval := by rwa [abs_of_pos hr]
  have h₂ : N*|-R| ∈ g.interval := by
    rw [abs_neg,abs_of_pos hR,show N*R = g.T-N*r by rw [ht]; ring]
    exact g.opposite hi
  have he : g.T = N*|r| + N*|-R| := by rw [ht,abs_neg,abs_of_pos hr,abs_of_pos hR]; ring
  have hd : g.T ≤ 2*(chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).T := by
    linarith only [hp.radius,ht,hp.outer,hp.inner]
  rw [← hp.body_eq]
  have hA := (signed₂ hp ho).tail hn hβ h₁
  have hB := (signed₃ hp ho).head hn hβ h₂
  have hB' : Ready g (chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny) N (p₃ R r a) (angle (n₃ a)) (-R) (-(-1)) β := by
    rw [neg_neg]
    exact hB
  simpa only [neg_neg,anchored,p₃] using hA.traps hB' hg hd h₁ he hr (neg_lt_zero.mpr hR)

end UniqueCFT.Entropy.Repair
end
