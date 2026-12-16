module

public import UniqueCFT.Lattice.Transfer.DiskPrediction
public import UniqueCFT.Entropy.Transfer.Best

/-!
# Markov separation by the time-zero magnetic germ

On compact upper and lower cylinders, finite-volume conditional odds
prove that the entire plane predicts the upper variable at least as
well as any lower variable. The Hilbert minimizer identity converts
this into exact conditional independence on the field law.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy Entropy.Transfer Entropy.Kosaki Narrow.Germ
open Coupling (localField localField_mono)
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem Realization.plane_best (r : Realization ν p a μ) :
    ∀ x ∈ lpMeas ℝ ℝ (localField positiveClosed) 2 μ.toMeasure,
    ∀ y ∈ lpMeas ℝ ℝ (localField lower) 2 μ.toMeasure,
      dist x ((germSpace μ Set.univ).starProjection x) ≤ dist x y := by
  let Q := (germSpace μ Set.univ).starProjection
  intro x hx y hy
  have h : ∀ u ∈ cylinderSet μ positiveClosed, dist u (Q u) ≤ dist u y := by
    intro u hu
    have hs : IsClosed {v | dist u (Q u) ≤ dist u v} :=
      isClosed_le continuous_const (continuous_const.dist continuous_id)
    exact (closure_minimal (fun _ hv => r.cylinder_best hu hv) hs)
      (local_cylinder_dense μ lower hy)
  have hs : IsClosed {u | dist u (Q u) ≤ dist u y} :=
    isClosed_le (continuous_id.dist Q.continuous) (continuous_id.dist continuous_const)
  exact (closure_minimal (fun _ hu => h _ hu) hs) (local_cylinder_dense μ positiveClosed hx)

theorem closed_germ_separation (hμ : IsSubsequentialScalingLimit ν p a μ) :
    GermSeparation (germSpace μ Set.univ)
      (lpMeas ℝ ℝ (localField positiveClosed) 2 μ.toMeasure)
      (lpMeas ℝ ℝ (localField lower) 2 μ.toMeasure) := by
  obtain ⟨s, _, ⟨r⟩⟩ := exists_realization hμ
  exact separation_of_best
    (fun _ hb => (local_sides (U := Set.univ) hμ zero_lt_one hb).2) r.plane_best

/-- Strict half-spaces as used by the reconstruction. -/
theorem germ_separation (hμ : IsSubsequentialScalingLimit ν p a μ) :
    GermSeparation (germSpace μ Set.univ)
      (lpMeas ℝ ℝ (localField {x | 0 < x 0}) 2 μ.toMeasure)
      (lpMeas ℝ ℝ (localField {x | x 0 < 0}) 2 μ.toMeasure) := by
  have hi : {x : Point 2 | 0 < x 0} ⊆ positiveClosed :=
    fun x hx => (show 0 < x 0 from hx).le
  have hj : {x : Point 2 | x 0 < 0} ⊆ lower :=
    fun x hx => (show x 0 < 0 from hx).le
  intro x hx y hy
  exact closed_germ_separation hμ x (lpMeas_mono _ (localField_mono hi) hx)
    y (lpMeas_mono _ (localField_mono hj) hy)

end UniqueCFT.Transfer
end
