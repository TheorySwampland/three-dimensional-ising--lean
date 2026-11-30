module

public import NonzeroQFT.AngularAERepresentative
public import NonzeroQFT.AngularGeneric

/-! Entire angular traces on the generic configurations of the rotation audit. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- A real plane rotation preserves the dot product of the two projected displacement vectors. -/
theorem projectedDisplacementDot_planeRotation {n : ℕ} (i j : Fin 3) (hij : i ≠ j)
    (θ : ℝ) (x : Config 2 n) (a b c d : Fin n) :
    projectedDisplacementDot i j (planeConfigRotation i j hij θ x) a b c d =
      projectedDisplacementDot i j x a b c d := by
  calc
    _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * projectedDisplacementDot i j x a b c d := by
      simp only [projectedDisplacementDot, planeConfigRotation, rotationConfigEquiv_apply,
        planeRotation, coordinatePlaneRotation_mulVec_left hij, coordinatePlaneRotation_mulVec_right hij]
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- At every real angle of a generic configuration, at least one coordinate in the
rotation plane strictly distinguishes all insertion labels. -/
theorem GenericProjectedConfig.injective_projection_or {n : ℕ} {i j : Fin 3}
    {x : Config 2 n} (hx : GenericProjectedConfig i j x) (hij : i ≠ j) (θ : ℝ) :
    Function.Injective (fun a => planeConfigRotation i j hij θ x a i) ∨
      Function.Injective (fun a => planeConfigRotation i j hij θ x a j) := by
  by_cases hi : Function.Injective (fun a => planeConfigRotation i j hij θ x a i)
  · exact Or.inl hi
  right
  obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp hi
  intro c d heq'
  by_contra hcd
  apply hx a b c d hab hcd
  rw [← projectedDisplacementDot_planeRotation i j hij θ x a b c d]
  change planeConfigRotation i j hij θ x a i = planeConfigRotation i j hij θ x b i at heq
  change planeConfigRotation i j hij θ x c j = planeConfigRotation i j hij θ x d j at heq'
  simp [projectedDisplacementDot, heq, heq']

/-- The all-real-angle estimate (A50) on the generic configurations of §8.3, where
no two projected pair displacements are orthogonal, is sufficient almost everywhere. -/
theorem hasConullAngularGrowth_of_generic {K : CorrelationKernel}
    (h : ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j)
      (x : Config 2 n), GenericProjectedConfig i j x →
        ∃ (F : ℂ → ℂ) (C : ℝ), 0 ≤ C ∧ Differentiable ℂ F ∧
          (∀ t : ℝ, F (t : ℂ) = (K n (planeConfigRotation i j hij t x) : ℂ)) ∧
          (∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))) : HasConullAngularGrowth K :=
  fun n hn he i j hij => (ae_genericProjectedConfig n i j hij).mono fun x hx => h n hn he i j hij x hx

end ConstructiveQFT.Model.Ising3D.ScalingLimit
