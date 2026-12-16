module

public import UniqueCFT.Lattice.Report.Critical
public import UniqueCFT.Lattice.Report.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform flattening for fixed local readings of the actual letters.
Choose the protection radius for a desired tolerance first. Its finite
number of letters can then be held fixed as the block factor grows.
Only vanishing influence per letter is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing Filter Real
open scoped Topology

/-- The spin supports of the tested entries are near the given center.
Those outside the protected set J are far from it. -/
structure Protected {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (K : I → Instrument A) (S J : Finset I) (d : ℕ) : Prop where
  subset : S ⊆ J
  geometry : ∃ (o : Site) (r : ℕ), 0 < r ∧
    (∀ i ∈ S, ∀ x ∈ (K i).sites, latticeRadius (x - o) ≤ r) ∧
    (∀ i ∈ Jᶜ, ∀ x ∈ (K i).sites, d * r ≤ latticeRadius (x - o))

/-- Pick the scale separation and the total log-oscillation tolerance
uniformly over the instruments and all observed outputs. -/
theorem exists_flat_posterior (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ δ > 0, ∀ {I A B : Type*} [Fintype I] [DecidableEq I]
      [Fintype A] [Fintype B] (K : I → Instrument A) (T : (I → A) → Law B)
      (S J : Finset I) (f : (I → A) → ℝ) (y : B),
      Protected K S J d → Reads S f → (∀ x, |f x| ≤ 1) →
      LogOscillation J (fun x => (T x).mass y) δ →
      let p := (Instrument.array K).law ν.val
      |(p.posterior T y).mean f - p.mean f| ≤ ε := by
  obtain ⟨b, C, hb, _, hbound⟩ := exists_critical_posterior_bound ν
  obtain ⟨a, _, hcost⟩ := exists_density_cost_le_half ν (C / ε)
  let d := max b a
  have hδ : 0 < log (1 + ε / 2) := log_pos (lt_add_of_pos_right _ (half_pos hε))
  refine ⟨d, hb.trans (le_max_left _ _), _, hδ, ?_⟩
  intro I A B _ _ _ _ K T S J f y hp hf hf' hosc
  obtain ⟨o, r, hr, hs, ht⟩ := hp.geometry
  have hle := hbound K T y o r (d * r) J S f _ hr (Nat.mul_le_mul_right _ (le_max_left _ _))
    hp.subset hs ht hf hf' hosc
  have hc := hcost r (d * r) hr (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hc
  rw [exp_log (by positivity : 0 < 1 + ε / 2)] at hle
  exact hle.trans (by linarith only [hc])

/-- In a fixed protection region the window rule flattens uniformly as
soon as the scale per letter tends to zero. One may take scale = gain / b³. -/
theorem eventually_flat_window (ν : CriticalState)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (M L m : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ N : ℕ, ∀ᶠ n in atTop, ∀ {I A B O P : Type*} [Fintype I]
      [DecidableEq I] [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]
      (K : I → Instrument A) (cell : I → O) (W : Window cell A B P)
      (S J : Finset I) (f : (I → A) → ℝ) (y : O → B),
      W.Regular M L m → Protected K S J d → J.card ≤ N →
      Reads S f → (∀ x, |f x| ≤ 1) →
      let p := (Instrument.array K).law ν.val
      |(p.posterior (W.rule (s n)).joint y).mean f - p.mean f| ≤ ε := by
  obtain ⟨d, hd, δ, hδ, h⟩ := exists_flat_posterior ν hε
  refine ⟨d, hd, ?_⟩
  intro N
  have ht : Tendsto (fun n => (N : ℝ) * (L * (|s n| * (M * 2)) / m)) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul, mul_zero, zero_div] using
      (((hs.abs.mul_const (M * 2)).const_mul L).div_const m).const_mul (N : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro I A B O P _ _ _ _ _ _ K cell W S J f y hw hp hj hf hf'
  refine h K (W.rule (s n)).joint S J f y hp hf hf' ?_
  intro x x' hxx'
  exact (((hw.influence (s n)).constant J y) x x' hxx').trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans hn.le)

end UniqueCFT.Report
end
