module

public import UniqueCFT.Entropy.Pulse.Short.Budget
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A dyadic width follows the physical shoulder from below. Its index
tends to infinity along every positive real sequence of step lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}
open Geometry.Pulse.Short PulseWord MeasureTheory

namespace Period

variable {a τ h ρ κ G : ℝ}

/-- The first admissible dyadic scale differs from the prescribed
physical width by a factor at most two. -/
theorem dyadic (ha : 0 < a) (ht : 0 < τ) :
    ∃ n : ℝ → ℕ, Tendsto n (𝓝[>] 0) atTop ∧
      ∀ᶠ h in 𝓝[>] 0, a/2^(n h) ≤ τ*h ∧ τ*h ≤ 2*(a/2^(n h)) := by
  have he (h : ℝ) : ∃ n : ℕ, 0 < h → τ*h ≤ a →
      a/2^n ≤ τ*h ∧ τ*h ≤ 2*(a/2^n) := by
    by_cases hp : 0 < h ∧ τ*h ≤ a
    · have h₁ : 0 < τ*h := mul_pos ht hp.1
      obtain ⟨j, hj, hk⟩ := exists_nat_pow_near ((one_le_div h₁).mpr hp.2)
        (by norm_num : (1:ℝ) < 2)
      refine ⟨j+1, fun _ _ => ?_⟩
      rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
      rw [pow_succ] at hk ⊢
      exact ⟨(by linarith only [(div_lt_iff₀ h₁).mp hk]),
        (by linarith only [(le_div_iff₀ h₁).mp hj])⟩
    · exact ⟨0, fun hh h₁ => (hp ⟨hh,h₁⟩).elim⟩
  choose n hn using he
  have h0 : Tendsto (fun h : ℝ => τ*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul τ
  have hgood : ∀ᶠ h in 𝓝[>] 0, a/2^(n h) ≤ τ*h ∧ τ*h ≤ 2*(a/2^(n h)) :=
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and (h0.eventually_le_const ha)).mono fun h hh => hn h hh.1 hh.2
  refine ⟨n, tendsto_atTop.mpr fun m => ?_, hgood⟩
  filter_upwards [hgood, h0.eventually_lt_const
    (show 0 < a/2^m by positivity)] with h hh hm
  by_contra! hl
  exact not_le_of_gt hm ((div_le_div_of_nonneg_left ha.le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl.le)).trans hh.1)

theorem scale_estimate {B : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (ht : 0 < τ) (hh : 0 < h)
    (hg : 0 ≤ G) (hk : 0 ≤ κ) {n : ℕ} (hρ : ρ = a/2^n)
    (hsmall : τ*h ≤ 2*ρ) :
    G/(a*ρ) * (2 * (B*h * (κ * (B*h)^2))) ≤
      (8*B^3*κ/τ^2) * (G/2^n) * h := by
  have hp : 0 < ρ := by rw [hρ]; positivity
  have hs : (h/ρ)^2 ≤ (2/τ)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [div_le_div_iff₀ hp ht, mul_comm h]
    exact hsmall
  calc
    _ = (2*B^3*κ * (G/2^n) * h) * (h/ρ)^2 := by rw [hρ]; field_simp
    _ ≤ (2*B^3*κ * (G/2^n) * h) * (2/τ)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end Period

end UniqueCFT.Entropy.Pulse.Short
end
