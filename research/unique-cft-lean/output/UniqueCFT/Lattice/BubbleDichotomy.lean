module

public import UniqueCFT.Field.Reflection
public import UniqueCFT.Lattice.BubbleTransfer

/-! The radial Hankel dichotomy on arbitrary actual tangents reduces the
strict lattice powers to excluding the Coulomb two-point kernel on each
tangent at a single probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Exclusion of the full Coulomb law on separated pairs rules out the
radial equality case and yields strict decrease throughout the axis. -/
theorem strict_anti_of_not_coulomb (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ A : ℝ, 0 < A → ¬ ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v)) :
    StrictAntiOn (fun t => t * radial K t) (Set.Ioi 0) := by
  rcases radial_strict_or_coulomb hμ hK with hstrict | ⟨A, hA, hC⟩
  · exact hstrict
  exfalso
  apply h A hA
  intro u v huv
  have hsymm : radius (v - u) = radius (u - v) := by
    rw [← neg_sub u v]
    simp only [radius, Pi.neg_apply, neg_sq]
  rw [radial_pair hμ hK huv, hsymm, hC _ (radius_pos_of_ne _ (sub_ne_zero.mpr huv))]

/-- The Coulomb exclusion suffices to obtain a strict drop, without
assuming that two different tangent sequences have the same law. -/
theorem radial_drop_of_not_coulomb
    (h : ∀ {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
        ∀ A : ℝ, 0 < A → ¬ ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v)) :
    RadialDrop ν p := by
  apply radial_drop_of_strict_anti
  intro a μ K ht hk
  exact strict_anti_of_not_coulomb ht hk (h ht hk)

end UniqueCFT.TwoPoint
end
