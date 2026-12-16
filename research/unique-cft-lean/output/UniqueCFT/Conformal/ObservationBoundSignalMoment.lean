module

public import UniqueCFT.Conformal.ObservationBoundSpin
public import UniqueCFT.Lattice.Observation.SignalMarginal

/-! Whole-domain moment bounds for the actual infinite-volume spin
marginal. Only the nonzero sensors count towards the diameter, so the
ambient finite pattern may include unused sites arbitrarily far away. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open Signal Overlap
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset Site}

/-- The geometry and dose hypotheses for a fixed physical observation window. -/
structure BoundedReadout (ν : CriticalState) (R L d : ℝ) (u : ↥S → E) : Prop where
  orthogonal : Signal.Orthogonal u
  diameter : ∀ i j, u i ≠ 0 → u j ≠ 0 →
    (latticeRadius (j.val - i.val) : ℝ) ≤ L * R
  dose : ∀ i, ‖u i‖ ^ 2 ≤ d / varianceScale ν R

/-- Removing the zero directions has no effect on any spin signal. -/
theorem linear_active (u : ↥S → E) :
    linear (fun i : {j // u j ≠ 0} => u i.val) (Gibbs.spin (fun i => i.val)) =
      linear u value := by
  funext ω
  unfold linear
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have h : u i = 0 := by_contra fun hn => hi ⟨⟨i, hn⟩, rfl⟩
    rw [h, smul_zero]
  · intro i
    rfl

universe w

/-- A uniform amplified second moment for the true pattern masses. -/
theorem exists_signal_second_moment (ν : CriticalState) {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (u : ↥T → F),
        BoundedReadout ν R L d u →
        RpowBound (stdGaussian F) (Mixture.density (mass ν T)
          (fun ω => t • linear u value ω)) 2 K := by
  obtain ⟨K, hK, h⟩ := Gibbs.exists_marginal_second_moment.{0,w} ν hL hd t
  refine ⟨K, hK, ?_⟩
  intro R hR T F _ _ _ _ _ u hu
  let A := {j // u j ≠ 0}
  have hA : Function.Injective (fun i : A => i.val) := Subtype.val_injective
  have hv : Signal.Orthogonal (fun i : A => u i.val) :=
    fun _ _ hne => hu.orthogonal (hA.ne hne)
  have hb := h R hR _ hA (fun i j => hu.diameter _ _ i.property j.property)
    _ hv (fun i => hu.dose i.val)
  rw [← linear_active u]
  exact hb

/-- Positive and inverse moments of any fixed order, with no smallness
condition on the dose. -/
theorem exists_signal_moments (ν : CriticalState) {L d a : ℝ}
    (hL : 0 < L) (hd : 0 < d) (ha : 1 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (u : ↥T → F),
        BoundedReadout ν R L d u →
        let P := Mixture.density (mass ν T) (linear u value)
        RpowBound (stdGaussian F) P a K ∧ RpowBound (stdGaussian F) P (-a) K := by
  obtain ⟨K, hK, h⟩ := exists_signal_second_moment.{w} ν hL hd (Mixture.amplification a)
  refine ⟨K, hK, ?_⟩
  intro R hR T F _ _ _ _ _ u hu
  exact Mixture.rpowBound_of_amplified _ _ (mass_nonneg ν T) (mass_sum ν T) ha (h R hR u hu)

/-- Every fixed absolute log moment on the common Gaussian reference. -/
theorem exists_signal_log_moment (ν : CriticalState) {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (u : ↥T → F),
        BoundedReadout ν R L d u →
        AbsMomentBound (stdGaussian F)
          (fun y => Real.log (Mixture.density (mass ν T) (linear u value) y)) m K := by
  obtain ⟨K, hK, h⟩ := exists_signal_moments.{w} ν hL hd (a := 1) le_rfl
  refine ⟨m.factorial * (1 + K),
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (add_pos zero_lt_one hK), ?_⟩
  intro R hR T F _ _ _ _ _ u hu
  exact AbsMomentBound.log_of_inverse (Mixture.isDensity _ _ (mass_nonneg ν T) (mass_sum ν T))
    (h R hR u hu).2 m

end UniqueCFT.Observation.Spin
end
