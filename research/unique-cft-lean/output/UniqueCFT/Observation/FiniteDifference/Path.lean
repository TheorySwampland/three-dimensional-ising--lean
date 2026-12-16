module

public import UniqueCFT.Observation.Entropy.Patch
public import UniqueCFT.Observation.FiniteDifference.Limit

/-! From a pair of local deformation paths to the observation-table
difference bound. The signs can use different numbers of patches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- A path beginning at u and ending at v, with a uniform microscopic
log estimate for each patch under either input model. The inputs are
the endpoint laws of the full path, not the individual patch laws. -/
def HasLogPath (l : Filter ι) (Γ : ∀ i, Measure (Ω i))
    (u v : ∀ i, Ω i → ℝ) (C A N h δ : ℝ) (k : ℕ) : Prop :=
  ∃ (P : ℕ → ∀ i, Ω i → ℝ) (n : ℕ → ℕ),
    P 0 = u ∧ P (patchOffset n (k + 1)) = v ∧
    (∀ j ≤ k, (n j : ℝ) ≤ C * N ^ 3) ∧
    ∀ g ∈ ({u, v} : Set (∀ i, Ω i → ℝ)), ∀ j ≤ k, ∀ t < n j,
      LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
        (fun i x => Real.log (P (patchOffset n j + t + 1) i x) -
          Real.log (P (patchOffset n j + t) i x))
        (A * (N * patchRadius j * h) ^ (1 - δ))

variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v w F : ∀ i, Ω i → ℝ}
variable {C A B N L h δ ε : ℝ} {k : ℕ}

/-- The two laws in the entropy comparison have the very same bound. -/
theorem HasLogPath.limLogSquareBound (hp : HasLogPath l Γ u v C A N h δ k)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hB : C * A ≤ B) (hL : (2 : ℝ) ^ k = L) :
    LimLogSquareBound l Γ u v (B * N ^ 4 * L * h ^ (1 - δ)) := by
  obtain ⟨P, n, hu, hv, hn, hP⟩ := hp
  have hbound (g) (hg : g ∈ ({u, v} : Set (∀ i, Ω i → ℝ))) :
      LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
        (fun i x => Real.log (v i x) - Real.log (u i x)) (B * N ^ 4 * L * h ^ (1 - δ)) := by
    have h₀ := LimL2Bound.global_change (fun j i x => Real.log (P j i x))
      n k hA hN hh hδ hn (hP g hg)
    rw [hu, hv] at h₀
    rw [← hL]
    exact h₀.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)) (Real.rpow_nonneg hh _))
  exact ⟨hbound u (by simp), hbound v (by simp)⟩

/-- The two paths give the table's first error term. Their patch bounds
may come from different local splittings and microscopic cutoffs. -/
theorem eventually_likelihood_difference_of_paths
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hB : C * A ≤ B) (hL : (2 : ℝ) ^ k = L)
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i))
    (hw : ∀ᶠ i in l, IsDensity (Γ i) (w i))
    (hv' : HasLogPath l Γ u v C A N h δ k) (hw' : HasLogPath l Γ u w C A N h δ k)
    (hm : ∀ᶠ i in l, AEMeasurable (F i) (Γ i))
    (hF : ∀ᶠ i in l, ∀ᵐ x ∂Γ i, |F i x| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ i in l,
      |(expectation (Γ i) (v i) (F i) - expectation (Γ i) (w i) (F i)) / (2 * h) -
        logCovariance (Γ i) (u i) (v i) (w i) (F i) / (2 * h)| ≤
        4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) + ε :=
  eventually_likelihood_difference_holder hu hv hw
    (hv'.limLogSquareBound hA hN hh.le hδ hB hL)
    (hw'.limLogSquareBound hA hN hh.le hδ hB hL) hm hF hh hε

end UniqueCFT.Observation
end
