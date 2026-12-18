module

public import StressTensor.Local.Grid.Double.Splice

/-! The splice is isometric, so the amplified one-report estimates hold
without a factor of two.  Only the cardinality of the enclosing window
enters the bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open StressTensor.Affine (Space signal prior strength)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

universe u

theorem amplified (ν : CriticalState) (M : ℕ) (r : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : ℕ), 0 < s → ∀ {D : Finset Site}, D ⊆ Box s M →
      ∀ {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
        [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ Z]
        (J : Space D →ₗᵢ[ℝ] Z), RpowBound (stdGaussian Z) (density (prior ν D)
          (fun i => r • J (signal D (strength ν s) i))) 2 B := by
  obtain ⟨K,_,hk⟩ := Affine.Amplified.density_bound ν one_pos r
  refine ⟨Real.exp (K * (2 * (M:ℝ) + 1) ^ 6),Real.exp_pos _,?_⟩
  intro s hs D hD Z _ _ _ _ _ J
  have hv : (D.card : ℝ) ≤ (2 * (M:ℝ) + 1)^3 * (s:ℝ)^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hD)).trans (volume_bound hs M)
  have h := hk s (2 * M + 1) (by exact_mod_cast hs) (by linarith [Nat.cast_nonneg (α := ℝ) M])
    D (strength ν s) hv (fun _ _ => (UniqueCFT.Sharp.amplitude_sq ν (Nat.cast_pos.mpr hs)).le)
  refine Affine.Amplified.second_projected
    (fun i => r • signal D (strength ν s) i) _ (fun _ _ => rfl) ?_ h
  intro i j
  rw [← J.map_smul,← J.map_smul,J.inner_map_map]

theorem moments (ν : CriticalState) (M : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ {D : Finset Site}, D ⊆ Box s M →
      ∀ T : Finset ↥D, RpowBound (pure D) (q ν s T) β K ∧
        RpowBound (pure D) (q ν s T) (-β) K := by
  obtain ⟨K,hK,h⟩ := amplified.{0} ν M (amplification β)
  refine ⟨K,hK,?_⟩
  intro s hs D hD T
  rw [show q ν s T = _ from funext (spliced T ν s)]
  exact rpowBound_of_amplified _ _ (Affine.prior_nonneg _ _) (Affine.prior_total _ _) hβ
    (h s hs hD (splice T))

variable {s : ℕ → ℕ} {M : ℕ} {D : ℕ → Finset Site} (ν : CriticalState)
    (hD : ∀ n, D n ⊆ Box (s n) M) (hs : Tendsto s atTop atTop)
    (T : ∀ n, Finset ↥(D n))

include hD hs

theorem high :
    ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure (D n)) (fun y => q ν (s n) (T n) y ^ 8) B := by
  obtain ⟨K,_,hK⟩ := moments ν M (β := 16) (by norm_num)
  refine ⟨Real.sqrt K,?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  apply l2_moment (q_continuous _ _ _).measurable
  rw [show ((8*2:ℕ) : ℝ) = 16 by norm_num]
  exact (hK _ hn (hD n) (T n)).1

theorem inverse :
    ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure (D n)) (fun y => (q ν (s n) (T n) y ^ 4)⁻¹) B := by
  obtain ⟨K,_,hK⟩ := moments ν M (β := 8) (by norm_num)
  refine ⟨Real.sqrt K,?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  apply l2_negative (q_continuous _ _ _).measurable (fun _ => (q_positive _ _ _ _).le)
  rw [show ((4*2:ℕ) : ℝ) = 8 by norm_num]
  exact (hK _ hn (hD n) (T n)).2

end StressTensor.Local.Grid.Double
