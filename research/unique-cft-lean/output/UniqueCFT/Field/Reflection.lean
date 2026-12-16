module

public import UniqueCFT.Field.ReflectionCluster
public import UniqueCFT.Analysis.Hankel

/-! Reflection bounds on the two-point kernel of each individual tangent.
None of the conclusions require uniqueness or scaling covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- The radial kernel is convex at positive separations. -/
theorem radial_convex (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : ConvexOn ℝ (Ioi 0) (radial K) :=
  (radial_rp hμ hK).convex (radial_smooth hK).continuousOn

/-- Reflection positivity after transverse integration and time differencing. -/
theorem radial_hankel_derivative (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    HankelPositive (fun t => -deriv (fun s => s * radial K s) t) :=
  (radial_rp hμ hK).hankel_derivative ((radial_smooth hK).of_le (by simp))
    (radial_antitone hμ hK) (radial_tendsto_zero hμ hK)

/-- Either the radius times the two-point kernel decreases strictly at all
positive scales, or the two-point kernel is a positive Coulomb kernel. -/
theorem radial_strict_or_coulomb (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    StrictAntiOn (fun t => t * radial K t) (Ioi 0) ∨
      ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → radial K t = A / t := by
  rcases (radial_rp hμ hK).strictAntiOn_or_coulomb ((radial_smooth hK).of_le (by simp))
    (radial_antitone hμ hK) (radial_tendsto_zero hμ hK) with h | ⟨A, hA⟩
  · exact Or.inl h
  · obtain ⟨s, hs, hp⟩ := radial_positive_somewhere hμ hK
    rw [hA s hs, lt_div_iff₀ hs, zero_mul] at hp
    exact Or.inr ⟨A, hp, hA⟩

/-- The sharp inverse-distance comparison holds before the Coulomb case
has been excluded. -/
theorem radial_weighted_antitone (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    AntitoneOn (fun t => t * radial K t) (Ioi 0) := by
  rcases radial_strict_or_coulomb hμ hK with h | ⟨A, _, hA⟩
  · exact h.antitoneOn
  intro s hs t ht _
  change t * radial K t ≤ s * radial K s
  rw [hA t ht, hA s hs, mul_div_cancel₀ _ (ne_of_gt ht), mul_div_cancel₀ _ (ne_of_gt hs)]

/-- The unweighted two-point function decreases strictly in both cases. -/
theorem radial_strictAntiOn (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : StrictAntiOn (radial K) (Ioi 0) := by
  intro s hs t ht hst
  have hp : 0 < radial K t := by
    refine lt_of_le_of_ne (radial_nonneg hμ hK ht) fun hz => ?_
    obtain ⟨r, hr, hpos⟩ := radial_positive_somewhere hμ hK
    exact hpos.ne' ((radial_rp hμ hK).hankel.eq_zero_of_zero ht hz.symm hr)
  exact (mul_lt_mul_iff_right₀ (show 0 < s from hs)).mp
    ((mul_lt_mul_of_pos_right hst hp).trans_le (radial_weighted_antitone hμ hK hs ht hst.le))

end UniqueCFT
end
