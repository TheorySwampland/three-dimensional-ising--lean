module

public import NonzeroQFT.InsertionSpectrumCutoff
public import NonzeroQFT.InsertionSpectrumMomentTransfer
public import NonzeroQFT.InsertionTail

/-! # The real-vector spectral error of a bounded insertion

The actual orbit of a self-adjoint insertion supplies all even moments of its scalar
spectral measure. Applying the logarithmic moment estimate gives the uniform vector
tail in (A36) for the bounded spectral cutoff, with an explicit decay constant.
-/

public section
noncomputable section

open Hilbert6.Spectral.Unbounded MeasureTheory

namespace NonzeroQFT

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- Scalar spectral moments of vectors in every operator power domain. -/
theorem insertionSpectrum_moment_eq (hA : IsSelfAdjoint A) (v : ℕ → A.domain)
    (hv : ∀ n, A (v n) = (v (n + 1) : H)) (n : ℕ) :
    Integrable (fun s : ℝ => |s| ^ (2 * n)) ((spectralMeasure hA).assoc (v 0 : H)) ∧
      (∫ s : ℝ, |s| ^ (2 * n) ∂((spectralMeasure hA).assoc (v 0 : H))) = ‖(v n : H)‖ ^ 2 := by
  let ν (j : ℕ) := (spectralMeasure hA).assoc (v j : H)
  have (j : ℕ) : IsFiniteMeasure (ν j) := inferInstanceAs
    (IsFiniteMeasure ((spectralMeasure hA).assoc (v j : H)))
  have hnext (j : ℕ) : ν (j + 1) = (ν j).withDensity
      (fun x : ℝ => (‖(x : ℂ)‖₊ : ENNReal) ^ 2) := by
    change (spectralMeasure hA).assoc (v (j + 1) : H) = _
    rw [← hv]
    exact insertionSpectrum_assoc_apply hA (v j)
  obtain ⟨hI, hM⟩ := insertionSpectrum_moment_transfer ν hnext n
  refine ⟨hI, hM.trans ?_⟩
  change ((spectralMeasure hA).assoc (v n : H) Set.univ).toReal = _
  rw [assoc_univ_eq, ENNReal.toReal_ofReal (by positivity)]

/-- Uniform estimate (A36) for `‖A v - A 1_{[-R,R]}(A) v‖` from the log moment
growth (A35) of actual iterates. The threshold depends only on `D` and `k`. -/
theorem insertionSpectralCutoff_tail (D : ℝ) (k : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (A : K →ₗ.[ℂ] K) (hA : IsSelfAdjoint A) (v : ℕ → K),
      (∀ n, (v n, v (n + 1)) ∈ A.graph) → ∀ (B R : ℝ), 0 < B → 0 ≤ R →
      q₀ ≤ R ^ 2 / B →
      (∀ n : ℕ, ‖v n‖ ^ 2 ≤ D * (1 + (n : ℝ)) ^ (2 * k) *
        (B * Real.log (Real.exp 1 + n)) ^ n) →
      ‖v 1 - insertionSpectralCutoff hA R (v 0)‖ ≤
        Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B))) := by
  obtain ⟨q₀, hq₀, htail⟩ := insertionTail_of_moment_bound D k
  refine ⟨q₀, hq₀, ?_⟩
  intro K _ _ _ A hA v hv B R hB hR hq hm
  choose w hw hw' using fun n => A.mem_graph_iff.mp (hv n)
  have hstep (n : ℕ) : A (w n) = (w (n + 1) : K) := (hw' n).trans (hw _).symm
  have h := htail ((spectralMeasure hA).assoc (w 0 : K)) B R hB hR hq
    (fun n => ⟨(insertionSpectrum_moment_eq hA w hstep n).1,
      (insertionSpectrum_moment_eq hA w hstep n).2.trans_le (by simpa only [hw] using hm n)⟩)
  rwa [← norm_sub_insertionSpectralCutoff_sq hA hR (w 0), Real.sqrt_sq (norm_nonneg _), hw', hw] at h

end NonzeroQFT
