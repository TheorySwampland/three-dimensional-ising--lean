module

public import NonGaussianQFT.Fourier.HankelPoisson
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-! Fourier comparison for even, summable, reflection-positive sequences on the integer line. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open Filter
open scoped Topology

private theorem tsum_even {f : ℤ → ℝ} (hf : Summable fun n : ℕ => f n)
    (heven : ∀ n, f (-n) = f n) :
    (∑' n : ℤ, f n) = 2 * (∑' n : ℕ, f n) - f 0 := by
  have heq (n : ℕ) : f (-(n + 1 : ℤ)) = f ((n + 1 : ℕ) : ℤ) := by
    rw [heven, Nat.cast_add, Nat.cast_one]
  have hn : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    simp_rw [heq]
    exact (summable_nat_add_iff 1).2 hf
  rw [tsum_of_nat_of_neg_add_one hf hn, hf.tsum_eq_zero_add]
  simp_rw [heq, Nat.cast_zero]
  ring

private theorem tendsto_hankelAbel {b : ℤ → ℝ} (hb : Summable b)
    (heven : ∀ n, b (-n) = b n) (s : ℝ) :
    Tendsto (fun ρ => hankelAbel (fun n : ℕ => b n) ρ s) (𝓝[<] 1)
      (𝓝 (∑' n : ℤ, b n * Real.cos (s * n))) := by
  let f (n : ℤ) := b n * Real.cos (s * n)
  have hf : Summable fun n : ℕ => f n := by
    apply (hb.norm.comp_injective (Nat.cast_injective (R := ℤ))).of_norm_bounded
    intro n
    dsimp only [f, Function.comp_apply]
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hfe (n : ℤ) : f (-n) = f n := by
    simp only [f, heven, Int.cast_neg, mul_neg, Real.cos_neg]
  have ht : Tendsto (fun ρ : ℝ => ∑' n : ℕ, f n * ρ ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, f n)) := by
    refine tendsto_tsum_of_dominated_convergence hf.norm (fun n => ?_) ?_
    · have hρ : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [one_pow, mul_one] using (hρ.pow n).const_mul (f n)
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ n
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hρ.1 _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.1 hρ.2.le)
  rw [tsum_even hf hfe]
  simpa only [hankelAbel, f, Int.cast_natCast, Int.cast_zero, Nat.cast_zero, mul_zero,
    Real.cos_zero, mul_one] using (ht.const_mul 2).sub_const (f 0)

/-- The Fourier transform of an even summable sequence with both site and bond Hankel
positivity is nonnegative and antitone in dispersion. Multiplication by the dispersion
reverses the order. All real frequencies are allowed, including the zero mode. -/
theorem hankel_spectrum_comparison (b : ℤ → ℝ) (hb : Summable b) (heven : ∀ n, b (-n) = b n)
    (hh : ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → ℝ) (n : ℕ), n ≤ 1 →
      0 ≤ ∑ i, ∑ j, c i * c j * b ((n + d i + d j : ℕ) : ℤ))
    {s t : ℝ} (hω : dispersion s ≤ dispersion t) :
    0 ≤ ∑' n : ℤ, b n * Real.cos (s * n) ∧
      (∑' n : ℤ, b n * Real.cos (t * n)) ≤ ∑' n : ℤ, b n * Real.cos (s * n) ∧
      dispersion s * (∑' n : ℤ, b n * Real.cos (s * n)) ≤
      dispersion t * (∑' n : ℤ, b n * Real.cos (t * n)) := by
  have hH : HankelPositive (fun n : ℕ => b n) := hankelPositive_of_two_delays hh
  have hB : ∃ M : ℝ, ∀ n : ℕ, |b n| ≤ M :=
    ⟨∑' n, |b n|, fun n => hb.abs.le_tsum n (fun _ _ => abs_nonneg _)⟩
  have hρ : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hs := tendsto_hankelAbel hb heven s
  have ht := tendsto_hankelAbel hb heven t
  have hc := hρ.mono fun _ h => hankelAbel_comparison hB hH h.1 h.2 hω
  exact ⟨ge_of_tendsto hs (hc.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto ht hs (hc.mono fun _ h => h.2.1),
    le_of_tendsto_of_tendsto (hs.const_mul _) (ht.const_mul _) (hc.mono fun _ h => h.2.2)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
