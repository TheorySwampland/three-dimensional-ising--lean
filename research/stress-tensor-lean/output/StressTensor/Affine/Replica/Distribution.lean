module

public import StressTensor.Affine.Replica.Layer
public import StressTensor.Affine.Replica.Overlap

/-! Removing the extra shell variables after taking the overlap moment.
The observation and both replicas have exactly the original marginal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Entropy (Pattern readPattern)
open UniqueCFT.Transfer (atom record integral_record)
open UniqueCFT.Observation.Signal (pairWeight)
open Translation
open scoped RealInnerProductSpace

variable (ν : CriticalState) {D : Finset Site} {κ : Type} (π : ↥D → κ) (n : ℕ)
    (b : Site → ℝ)

theorem layer_signal (σ : SpinConfiguration) :
    vector b (table π ν n 0) (readPattern (ambient π n) σ) = rawSignal D b σ := by
  ext i
  simp only [vector, table, record, layer, rawSignal, spinValue, WithLp.ofLp_toLp,
    extendSpin, dite_eq_left (ambient_contains π n i.property), readPattern]

theorem signal_law (F : Space D → ℝ) :
    (∑ ω, prior ν D ω * F (signal D b ω)) =
      ∑ ω, atom ν (ambient π n) ω * F (vector b (table π ν n 0) ω) := by
  rw [← integral_state ν D (fun ω => F (signal D b ω)),
    ← integral_record ν (ambient π n) (fun ω => F (vector b (table π ν n 0) ω))]
  simp only [signal_read, layer_signal]

theorem replica_law (F : Space D → Space D → ℝ) :
    (∑ σ, ∑ τ, prior ν D σ * prior ν D τ * F (signal D b σ) (signal D b τ)) =
      ∑ z, pairWeight (atom ν (ambient π n)) z *
        F (vector b (table π ν n 0) z.1) (vector b (table π ν n 0) z.2) := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, mul_assoc, ← Finset.mul_sum]
  rw [signal_law ν π n b (fun y => ∑ τ, prior ν D τ * F y (signal D b τ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signal_law ν π n b (F _)]

variable [DecidableEq κ]

/-- The absolute Laplace moment of the discarded physical signal. -/
def moment (t : ℝ) : ℝ :=
  let Q := fun y : Space D => y - block π y
  ∑ σ, ∑ τ, prior ν D σ * prior ν D τ *
    Real.exp (t * |⟪Q (signal D b σ), Q (signal D b τ)⟫|)

theorem moment_eq (t : ℝ) :
    moment ν π b t = ∑ z, pairWeight (atom ν (ambient π n)) z *
      Real.exp (t * |overlap π b (table π ν n 0) z|) :=
  replica_law ν π n b (fun x y => Real.exp (t * |⟪x - block π x, y - block π y⟫|))

end StressTensor.Affine.Replica
end
