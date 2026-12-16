module

public import UniqueCFT.Entropy.Pulse.Schedule
import Mathlib.Tactic.Linarith

/-! A cofinal sequence of finite pulse tables works at every positive
physical arm length. Round down at each step and discard the initial
terms on which the local estimates have not yet become valid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord Filter
open scoped Topology

variable {L : ℝ} {h : ℕ → ℝ}

theorem eventually_count (hL : 0 < L) (hh : Tendsto h atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, 0 < ⌊L / h n⌋₊ := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hh
  filter_upwards [hp, ht.eventually_lt_const hL] with n hn hl
  exact Nat.floor_pos.mpr ((one_le_div hn).mpr hl.le)

theorem tendsto_count_length (hL : 0 < L) (hh : Tendsto h atTop (𝓝[>] 0)) :
    Tendsto (fun n => (⌊L / h n⌋₊ : ℝ) * h n) atTop (𝓝 L) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hh
  have hlo : Tendsto (fun n => L - h n) atTop (𝓝 L) := by simpa using ht.const_sub L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hp] with n hn
    have ht' := (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one (L / h n))
    linarith only [ht']
  · filter_upwards [hp] with n hn
    exact (le_div_iff₀ hn).mp (Nat.floor_le (div_nonneg hL.le (show 0 < h n from hn).le))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R τ k b A : ℝ} {c : ℝ → ℝ → ℝ} {B e : ℕ → ℝ}

theorem schedule_of_tables (hL : 0 < L) (hA : 0 < A) (hh : Tendsto h atTop (𝓝[>] 0))
    (hB : Tendsto B atTop (𝓝 b)) (he : Tendsto (fun n => e n / h n) atTop (𝓝 0))
    (hT : ∀ᶠ n in atTop, ∃ T : Path.Table Ω c (h n) (B n),
      Path.Short T.loss T.signed (Sweep.armLimit c) (A * h n) (e n) ∧
      ∀ m, 0 < m → ∀ i, ReadsRun T N R τ k m i) :
    ∃ p : Schedule Ω c L b, p.Reads N R τ k := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp hT
  choose T hs hr using fun n => hj (n+j) (Nat.le_add_left _ _)
  have ht : Tendsto (fun n : ℕ => n+j) atTop atTop := tendsto_add_atTop_nat j
  have hm := eventually_count hL (hh.comp ht)
  let p : Schedule Ω c L b :=
    ⟨fun n => h (n+j), fun n => ⌊L / h (n+j)⌋₊, fun n => B (n+j), fun n => e (n+j),
      A, hA, hh.comp ht, hm, tendsto_count_length hL (hh.comp ht), hB.comp ht, he.comp ht,
      T, Eventually.of_forall hs⟩
  exact ⟨p, hm.mono fun n hn => hr n _ hn⟩

end UniqueCFT.Entropy.Pulse
end
