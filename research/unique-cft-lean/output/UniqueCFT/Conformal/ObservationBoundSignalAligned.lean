module

public import UniqueCFT.Conformal.ObservationBoundSignalMask
public import UniqueCFT.Observation.Entropy.Amplification

/-! Uniform likelihood estimates on every fixed aligned observation
domain. A single pair of constants works for all three models and all
masks, including masks that intersect individual lattice cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- The retained part of each individual signal vector. -/
def maskedSite (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    ↥(G.sites n) → (e.family n).span :=
  (e.stable n S).signal (e.site n j)

theorem maskedSignal_eq (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    (e.stable n S).signal (e.signal n j) = Signal.linear (e.maskedSite n S j) value :=
  (e.stable n S).signal_linear (e.site n j) value

theorem maskedDensity_eq (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    e.maskedDensity n S j =
      Mixture.density (mass ν (G.sites n)) (Signal.linear (e.maskedSite n S j) value) := by
  rw [maskedDensity, e.maskedSignal_eq]

/-- Uniform second moment for both the unmasked and masked signals at
any fixed amplification. -/
theorem eventually_amplified (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ j,
      RpowBound (stdGaussian (e.family n).span)
        (Mixture.density (mass ν (G.sites n)) (fun ω => t • e.signal n j ω)) 2 K ∧
      ∀ S, RpowBound (stdGaussian (e.family n).span)
        (Mixture.density (mass ν (G.sites n))
          (fun ω => t • (e.stable n S).signal (e.signal n j) ω)) 2 K := by
  obtain ⟨L, d, hL, hd, hb⟩ := e.eventually_boundedReadout
  obtain ⟨K, hK, h⟩ := exists_signal_second_moment.{0} ν hL hd t
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb] with n hn
  have hm : (1 : ℝ) ≤ G.m n := by exact_mod_cast G.positive n
  intro j
  refine ⟨h _ hm _ (hn j), ?_⟩
  intro S
  rw [e.maskedSignal_eq]
  exact h _ hm _ ((e.signalVectors n j).bounded_mask (e.stable n S) (hn j))

theorem eventually_moments {a : ℝ} (ha : 1 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ j,
      RpowBound (stdGaussian (e.family n).span) (e.density n j) a K ∧
      RpowBound (stdGaussian (e.family n).span) (e.density n j) (-a) K := by
  obtain ⟨K, hK, h⟩ := e.eventually_amplified (Mixture.amplification a)
  exact ⟨K, hK, h.mono fun n hn j =>
    Mixture.rpowBound_of_amplified _ (e.signal n j)
      (mass_nonneg ν _) (mass_sum ν _) ha (hn j).1⟩

theorem eventually_masked_moments {a : ℝ} (ha : 1 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ S j,
      RpowBound (stdGaussian (e.family n).span) (e.maskedDensity n S j) a K ∧
      RpowBound (stdGaussian (e.family n).span) (e.maskedDensity n S j) (-a) K := by
  obtain ⟨K, hK, h⟩ := e.eventually_amplified (Mixture.amplification a)
  exact ⟨K, hK, h.mono fun n hn S j =>
    Mixture.rpowBound_of_amplified _ ((e.stable n S).signal (e.signal n j))
      (mass_nonneg ν _) (mass_sum ν _) ha ((hn j).2 S)⟩

/-- Uniform absolute log moments against pure noise, with no inverse
moment assumption on the input law. -/
theorem eventually_log_moments (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ j,
      AbsMomentBound (stdGaussian (e.family n).span) (fun y => Real.log (e.density n j y)) m K ∧
      ∀ S, AbsMomentBound (stdGaussian (e.family n).span)
        (fun y => Real.log (e.maskedDensity n S j y)) m K := by
  obtain ⟨K, hK, h⟩ := e.eventually_amplified (Mixture.amplification 1)
  refine ⟨m.factorial * (1 + K), mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (add_pos zero_lt_one hK), ?_⟩
  filter_upwards [h] with n hn
  intro j
  exact ⟨AbsMomentBound.log_of_inverse (e.isDensity n j)
    (Mixture.rpowBound_inv_of_amplified _ (e.signal n j)
      (mass_nonneg ν _) (mass_sum ν _) (hn j).1) m,
    fun S => AbsMomentBound.log_of_inverse (e.masked_isDensity n S j)
      (Mixture.rpowBound_inv_of_amplified _ ((e.stable n S).signal (e.signal n j))
        (mass_nonneg ν _) (mass_sum ν _) ((hn j).2 S)) m⟩

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
