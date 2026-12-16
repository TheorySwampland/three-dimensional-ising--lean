module

public import UniqueCFT.Geometry.Pulse.RailLip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The error on the middle of a flat lift vanishes. Two collars
are paid at the full step height. The remaining two subintervals
can use a smaller error bound obtained recursively. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set MeasureTheory

variable {a l m r s b E β : ℝ} {g z : ℝ → ℝ}

theorem substep_base (hab : a ≤ b) (hg : Lip g) (hz : Lip z)
    (hβ : ∀ x ∈ Icc a b, |g x-z x| ≤ β) :
    (∫ x in a..b, |g x-z x|) ≤ β*(b-a) := by
  refine (intervalIntegral.integral_mono_on hab
    ((hg.continuous.sub hz.continuous).abs.intervalIntegrable _ _)
    intervalIntegrable_const hβ).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem substep_error (h₁ : a ≤ l) (h₂ : l ≤ m) (h₃ : m ≤ r) (h₄ : r ≤ s) (h₅ : s ≤ b)
    (hg : Lip g) (hz : Lip z) (hβ : ∀ x ∈ Icc a b, |g x-z x| ≤ β)
    (he : ∀ x ∈ Icc m r, z x = g x)
    (hl : (∫ x in a..l, |g x-z x|) ≤ E*(l-a))
    (hr : (∫ x in s..b, |g x-z x|) ≤ E*(b-s)) :
    (∫ x in a..b, |g x-z x|) ≤ E*((l-a)+(b-s)) + β*((m-l)+(s-r)) := by
  have hi (u v : ℝ) : IntervalIntegrable (fun x => |g x-z x|) volume u v :=
    (hg.continuous.sub hz.continuous).abs.intervalIntegrable _ _
  have h₀ := substep_base h₃ hg hz (β := 0) (fun x hx => by rw [he x hx,sub_self,abs_zero])
  have hx := substep_base h₂ hg hz (β := β)
    (fun x hx => hβ x ⟨h₁.trans hx.1,hx.2.trans (h₃.trans (h₄.trans h₅))⟩)
  have hy := substep_base h₄ hg hz (β := β)
    (fun x hx => hβ x ⟨(h₁.trans (h₂.trans h₃)).trans hx.1,hx.2.trans h₅⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a s) (hi s b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r s),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a m) (hi m r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l m)]
  linarith only [hl,hr,h₀,hx,hy]

theorem substep_full (hab : a ≤ b) (he : ∀ x, x ∉ Ioo a b → z x = g x) :
    (∫ x, |g x-z x|) = (∫ x in a..b, |g x-z x|) := by
  rw [intervalIntegral.integral_of_le hab]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [he x (fun h => hx ⟨h.1,h.2.le⟩),sub_self,abs_zero]

end UniqueCFT.Geometry.Pulse.Layer
end
