module

public import NonzeroQFT.ReflectionLimit
public import NonzeroQFT.MirrorBox

/-! Site-plane reflection positivity of the free nearest-neighbor box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Conditioned on the middle layer, the reflected halves have identical Gibbs
weights and factorize. The reference half-configuration cancels from the ratio. -/
theorem weight_free_factor {r : ℕ} (β : ℝ) (z : ZeroBoxConfig r) (p n b : PositiveBoxConfig r) :
    weight β .free (glueBoxConfig z p n) =
      weight β .free (glueBoxConfig z p b) * weight β .free (glueBoxConfig z n b) /
        weight β .free (glueBoxConfig z b b) :=
  timeMirror.weight_factor β z p n b

/-- Each middle-layer contribution to the unnormalized reflected expectation
is the squared modulus of a half-box expectation divided by a positive weight. -/
theorem freeBox_reflected_pairing (β : ℝ) (r : ℕ) (A : BoxConfig r → ℂ)
    (hA : ∀ σ τ, (∀ z : ↥(box r), 0 < z.val 0 → σ z = τ z) → A σ = A τ) :
    let q := (∑ σ, starRingEnd ℂ (A (σ ∘ reflectionBoxSite r)) * A σ *
      (weight β .free σ : ℂ)) / (∑ σ : BoxConfig r, (weight β .free σ : ℂ))
    q.im = 0 ∧ 0 ≤ q.re :=
  timeMirror.freeBox_reflected_pairing β r A hA

/-- The site-plane inequality for continuous positive-time observables of any
free thermodynamic limit, at any inverse temperature. -/
theorem IsFreeBoundaryState.spin_reflection_positive {β : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure SpinConfiguration} (h : IsFreeBoundaryState β ν) :
    LatticeSpinReflectionPositive ν :=
  h.latticeSpinReflectionPositive (freeBox_reflected_pairing β)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
