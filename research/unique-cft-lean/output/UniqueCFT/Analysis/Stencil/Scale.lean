module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balance truncation and finite-difference errors at a vanishing
positive width. A Gaussian tail evaluated at logarithmic height beats
every fixed power, with no lower bound required for the amplitude. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Stencil

open Filter
open scoped Topology

def PowerControl (g : ℝ → ℝ) : Prop :=
  ∃ C β : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ g h ∧ g h ≤ C * h ^ (-β)

def Rapid (e : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun h : ℝ => (h ^ ε)⁻¹ * e h) (𝓝[>] 0) (𝓝 0)

variable {g e : ℝ → ℝ} {ε : ℝ}

theorem PowerControl.nonneg (hg : PowerControl g) : ∀ᶠ h in 𝓝[>] 0, 0 ≤ g h := by
  obtain ⟨_,_,_,hc⟩ := hg
  exact hc.mono fun _ h => h.1

theorem PowerControl.order (hg : PowerControl g) (he : 0 < ε) :
    ∃ n : ℕ, Tendsto (fun h : ℝ => g h * (h^ε)^(n+1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,β,hC,hg⟩ := hg
  obtain ⟨n,hn⟩ := exists_nat_gt (β / ε)
  have hp : 0 < -β + ε * ((n+1 : ℕ) : ℝ) := by
    push_cast
    linarith only [(div_lt_iff₀ he).mp hn, he]
  have ht := ((Real.continuousAt_rpow_const 0 _ (.inr hp.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul C
  rw [Real.zero_rpow hp.ne', mul_zero] at ht
  refine ⟨n, squeeze_zero' ?_ ?_ ht⟩
  · filter_upwards [hg, self_mem_nhdsWithin] with h h₁ (h₂ : 0 < h)
    exact mul_nonneg h₁.1 (by positivity)
  filter_upwards [hg, self_mem_nhdsWithin] with h h₁ (h₂ : 0 < h)
  rw [Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁.2 (by positivity)

theorem log_tail (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun h : ℝ => h ^ a * Real.exp (-d * (Real.log h)^2)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    positivity
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (min 0 ((a-1)/d)))] with h (hh : 0 < h) hl
  have h₁ := hl.trans (min_le_left _ _)
  have h₂ := (le_div_iff₀ hd).mp (hl.trans (min_le_right _ _))
  change h ^ a * Real.exp (-d * (Real.log h)^2) ≤ h
  rw [Real.rpow_def_of_pos hh, ← Real.exp_add, ← Real.log_le_log_iff (by positivity) hh,
    Real.log_exp]
  linarith only [mul_le_mul_of_nonpos_left h₂ h₁]

theorem PowerControl.rapid (hg : PowerControl g) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ e h ∧
      e h ≤ C * g h * Real.exp (-d * (Real.log h)^2)) : Rapid e := by
  obtain ⟨D,β,hd',hg⟩ := hg
  intro ε _
  have ht := (log_tail (-ε + -β) hd).const_mul (C*D)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [he, self_mem_nhdsWithin] with h h₁ (h₂ : 0 < h)
    exact mul_nonneg (by positivity) h₁.1
  filter_upwards [he, hg, self_mem_nhdsWithin] with h h₁ h₂ (hh : 0 < h)
  refine (mul_le_mul_of_nonneg_left
    (h₁.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂.2 hC)
      (Real.exp_pos _).le)) (by positivity : 0 ≤ (h^ε)⁻¹)).trans_eq ?_
  rw [Real.rpow_add hh, Real.rpow_neg hh.le ε]
  ring

end UniqueCFT.Stencil
end
