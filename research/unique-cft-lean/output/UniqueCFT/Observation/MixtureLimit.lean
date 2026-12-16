module

public import UniqueCFT.Observation.MixtureExperiment
import Mathlib.Tactic.Positivity

/-! Local density and log estimates along a microscopic limit. Both finite
configuration spaces and all three Hilbert spaces can vary with the index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory Filter

variable {ι : Type*} {l : Filter ι} {E B F Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  (e : ∀ i, LocalExperiment (E i) (B i) (F i) (Ω i) (Ω' i))
  (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
  {t M A r H δ p K : ℝ}

/-- A geometric estimate at each fixed tensor order, together with
second moments at one larger amplitude, controls the local density change. -/
theorem density_change_of_tensor_limsup
    (ht : 1 < t) (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (hamp : ∀ᶠ i in l, RpowBound (e i).reference ((e i).firstAt t) 2 M ∧
      RpowBound (e i).reference ((e i).lastAt t) 2 M)
    (hsharp : ∀ n, limsup (fun i => (e i).discrepancy (b i) n) l ≤
      A * H ^ 2 * r ^ n * n.factorial) :
    LimL2Bound l (fun i => (e i).reference) (fun i z => (e i).last z - (e i).first z)
      (Real.sqrt (A / (1 - r)) * H) := by
  have hθ : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide))
  exact LimL2Bound.of_tensor_limsup (mul_nonneg zero_le_two hM)
    (inv_nonneg.mpr (sq_nonneg t)) hθ hA hr hr' hH
    (hamp.mono fun i h => (e i).tensorEstimate (b i) ht h.1 h.2) hsharp

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- The exterior factor cancels exactly. Only the interior likelihoods
need inverse moments, and only a positive moment is used for the input. -/
theorem log_change_of_tensor_limsup
    (ht : 1 < t) (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (hamp : ∀ᶠ i in l, RpowBound (e i).reference ((e i).firstAt t) 2 M ∧
      RpowBound (e i).reference ((e i).lastAt t) 2 M)
    (hsharp : ∀ n, limsup (fun i => (e i).discrepancy (b i) n) l ≤
      A * H ^ 2 * r ^ n * n.factorial)
    (hm : ∀ᶠ i in l, RpowBound (e i).reference (e i).first (-p) K ∧
      RpowBound (e i).reference (e i).last (-p) K ∧
      RpowBound (e i).reference (e i).input p K) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + K) * (Real.sqrt (A / (1 - r)) * H) ^ (1 - δ)) := by
  have hd := density_change_of_tensor_limsup e b ht hM hA hr hr' hH hamp hsharp
  exact hd.log_density_change_joint hδ hδ' hp (mul_nonneg (Real.sqrt_nonneg _) hH)
    (hm.mono fun i h => (e i).localMoments h.1 h.2.1 h.2.2)
    (Eventually.of_forall fun i => (e i).split_input)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).factor_pos)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).first_factor)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).last_factor)

end UniqueCFT.Observation.Mixture.LocalExperiment
end
