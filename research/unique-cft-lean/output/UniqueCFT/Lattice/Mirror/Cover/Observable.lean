module

public import UniqueCFT.Lattice.Mirror.Cover.Spin

/-! Mirror-odd observables on the two boundaries. Spin-flip evenness
provides a second crossing and turns the square-root density ratio
into a full ratio. The estimates use the original free spin average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open RandomCurrent RandomCurrent.Graph IsingI.BoxHit Filter

variable (ν : CriticalState) {M : ℕ} {C : ℝ}

/-- The odd channel on two separated concentric boundaries. -/
theorem exists_odd_shell (hC : 0 < C) (hb : PatchBound ν M C) :
    ∃ (b : ℕ) (D : ℝ), 1 ≤ b ∧ 0 < D ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ F H : (↥(box N) → Bool) → ℝ,
        (∀ σ, |F σ| ≤ 1) → (∀ σ, |H σ| ≤ 1) → OnShell r F → OnShell R H →
        (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
        |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * (F σ * H σ))| ≤
          (foldedBox N i).vacuum * (D * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r)) := by
  obtain ⟨D, hD, hd⟩ := exists_disagree_shell ν hC hb
  refine ⟨2, D, by decide, hD, ?_⟩
  intro r R hr hR i
  filter_upwards [hd r R hr hR i] with N hN
  intro F H hf hh hfr hhr ho
  exact (odd_frontShell (by omega) hf hh hfr hhr ho).trans
    (mul_le_mul_of_nonneg_left hN (foldedBox N i).vacuum_pos.le)

/-- The even-spin, odd-mirror channel on two separated boundaries. -/
theorem exists_even_odd_shell (hC : 0 < C) (hb : PatchBound ν M C) :
    ∃ (b : ℕ) (D : ℝ), 1 ≤ b ∧ 0 < D ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ F H : (↥(box N) → Bool) → ℝ,
        (∀ σ, |F σ| ≤ 1) → (∀ σ, |H σ| ≤ 1) → OnShell r F → OnShell R H →
        (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
        (∀ σ, F (fun x => !(σ x)) = F σ) →
        |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * (F σ * H σ))| ≤
          (foldedBox N i).vacuum * (D * ((r : ℝ) / R) * (density ν R / density ν r)) := by
  obtain ⟨D, hD, hd⟩ := exists_disagree_shell ν hC hb
  obtain ⟨b, A, _, hA, ha⟩ := exists_agree_shell ν
  refine ⟨max 2 b, A * D, by omega, mul_pos hA hD, ?_⟩
  intro r R hr hR i
  have hR₁ := (Nat.mul_le_mul_right r (le_max_left 2 b)).trans hR
  have hR₂ := (Nat.mul_le_mul_right r (le_max_right 2 b)).trans hR
  filter_upwards [hd r R hr hR₁ i] with N hN
  intro F H hf hh hfr hhr ho he
  refine (even_odd_frontShell (by omega) hf hh hfr hhr ho he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (foldedBox N i).vacuum_pos.le
  refine (mul_le_mul (ha r R hr hR₂ i N) hN (disagree_nonneg _ _ _)
    (mul_nonneg hA.le (Real.sqrt_nonneg _))).trans_eq ?_
  have hρ := div_nonneg (density_pos ν (by omega : 0 < R)).le (density_pos ν hr).le
  rw [show A * Real.sqrt (density ν R / density ν r) *
      (D * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r)) =
      A * D * ((r : ℝ) / R) * (Real.sqrt (density ν R / density ν r)) ^ 2 by ring,
    Real.sq_sqrt hρ]

end UniqueCFT.Mirror
end
