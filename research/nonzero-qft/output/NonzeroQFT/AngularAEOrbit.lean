module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import NonzeroQFT.AngularGeneration
public import NonzeroQFT.AngularVolume

import NonzeroQFT.AngularPeriod
import NonzeroQFT.AngularRigidity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Entire angular orbits specified at countably many angles almost everywhere. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter Function MeasureTheory

/-- Rotate every insertion of a configuration in the same coordinate plane. -/
def planeConfigRotation {n : ℕ} (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) :
    Config 2 n ≃L[ℝ] Config 2 n :=
  rotationConfigEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ)

theorem planeConfigRotation_add {n : ℕ} (i j : Fin 3) (hij : i ≠ j)
    (θ φ : ℝ) (x : Config 2 n) :
    planeConfigRotation i j hij (θ + φ) x =
      planeConfigRotation i j hij θ (planeConfigRotation i j hij φ x) := by
  simp only [planeConfigRotation, rotationConfigEquiv_apply, planeRotation_add hij,
    Matrix.mulVec_mulVec]

/-- Rotation in a coordinate plane preserves Lebesgue measure on joint configurations. -/
theorem measurePreserving_planeConfigRotation {n : ℕ} (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) :
    MeasurePreserving (planeConfigRotation (n := n) i j hij θ) :=
  measurePreserving_rotationConfigEquiv _ _

/-- For each fixed angle, almost every configuration has an entire angular orbit with the
envelope (A50) from `rotation-audit.md`. Agreement with the kernel is required at zero,
at the fixed angle, and at the rational angles and their quarter-turn translates. -/
def HasAEAngularGrowth (K : CorrelationKernel) : Prop :=
  ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ),
    ∀ᵐ x : Config 2 n ∂volume, ∃ (F : ℂ → ℂ) (C : ℝ),
      0 ≤ C ∧ Differentiable ℂ F ∧
      F 0 = (K n x : ℂ) ∧
      F (θ : ℂ) = (K n (planeConfigRotation i j hij θ x) : ℂ) ∧
      (∀ q : ℚ,
        F ((q : ℝ) : ℂ) = (K n (planeConfigRotation i j hij (q : ℝ) x) : ℂ) ∧
        F (((q : ℝ) + Real.pi / 2 : ℝ) : ℂ) =
          (K n (planeConfigRotation i j hij ((q : ℝ) + Real.pi / 2) x) : ℂ)) ∧
      (∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))

/-- Almost-everywhere quarter-turn invariance supplies a period on the rational orbit.
Continuity extends the period to real angles, and entire rigidity gives invariance at
the chosen angle. -/
theorem HasAEAngularGrowth.ae_planeRotation_invariant {K : CorrelationKernel}
    (h : HasAEAngularGrowth K) {n : ℕ} (hn : 0 < n) (he : Even n) (i j : Fin 3) (hij : i ≠ j)
    (hquarter : ∀ᵐ x : Config 2 n ∂volume,
      K n (planeConfigRotation i j hij (Real.pi / 2) x) = K n x) (θ : ℝ) :
    ∀ᵐ x : Config 2 n ∂volume, K n (planeConfigRotation i j hij θ x) = K n x := by
  let R (t : ℝ) := planeConfigRotation (n := n) i j hij t
  have hq : ∀ᵐ x : Config 2 n ∂volume, ∀ q : ℚ,
      K n (R (Real.pi / 2) (R (q : ℝ) x)) = K n (R (q : ℝ) x) :=
    ae_all_iff.2 fun q =>
      (measurePreserving_planeConfigRotation (n := n) i j hij (q : ℝ)).quasiMeasurePreserving.ae hquarter
  filter_upwards [h n hn he i j hij θ, hq] with x hgrowth hqx
  obtain ⟨F, C, hC, hF, h0, hθ, hrat, hbound⟩ := hgrowth
  have hc₁ : Continuous (fun t : ℝ => F ((t + Real.pi / 2 : ℝ) : ℂ)) :=
    hF.continuous.comp (Complex.continuous_ofReal.comp (continuous_id.add continuous_const))
  have hc₂ : Continuous (fun t : ℝ => F (t : ℂ)) := hF.continuous.comp Complex.continuous_ofReal
  have hreal : Periodic (fun t : ℝ => F (t : ℂ)) (Real.pi / 2) := by
    apply congrFun (Continuous.ext_on Rat.denseRange_cast hc₁ hc₂ ?_)
    rintro _ ⟨q, rfl⟩
    change F (((q : ℝ) + Real.pi / 2 : ℝ) : ℂ) = F ((q : ℝ) : ℂ)
    rw [(hrat q).2, (hrat q).1, add_comm (q : ℝ), planeConfigRotation_add]
    exact congrArg Complex.ofReal (hqx q)
  have hperiod := periodic_of_real_periodic (Complex.analyticOnNhd_univ_iff_differentiable.2 hF) hreal
  apply Complex.ofReal_injective
  exact hθ.symm.trans ((entire_eq_of_quarterTurn_of_angular_bound hC hF hperiod hbound θ).trans h0)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
