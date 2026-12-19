module

public import StressTensor.IsingIII.RealTime.Conservation.Bound
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The conservation law against a general complex Schwartz function,
tested between arbitrary magnetic vectors with two positive heat gaps. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (energy hasDerivAt_energy)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)

abbrev test (i : Fin 3) (f : 𝓢(Point 2, ℂ)) : 𝓢(Point 2, ℂ) :=
  LineDeriv.lineDerivOp (Pi.single i 1 : Point 2) f

theorem test_apply (i : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : Point 2) :
    test i f x = lineDeriv ℝ f x (Pi.single i 1) :=
  SchwartzMap.lineDerivOp_apply _ _ _

theorem parts (i j : Fin 3) (ξ η : GNS.space R) (f : 𝓢(Point 2, ℂ)) (k : Fin 3) :
    (∫ x, test k f x * current D M i j ξ η x) =
      -(∫ x, f x * lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1)) := by
  have he : (∫ x, f x * lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1)) =
      -(∫ x, test k f x * current D M i j ξ η x) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := Pi.single k 1)
      (f := ⇑f) (f' := ⇑(test k f)) (g := current D M i j ξ η)
      (g' := fun x => lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1))
      (current_integrable D M i j ξ η (test k f)) (derivative_integrable D M i j ξ η f k)
      (current_integrable D M i j ξ η f)
      (fun x _ => (f.hasFDerivAt x).hasLineDerivAt _)
      (fun x _ => current_direction D M i j ξ η x k)
  rw [he, neg_neg]

theorem heat_matrix (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T 2 ξ, D.stress M i j f ((timeHeat R).T 2 η)⟫_ℂ =
      ∫ x, f x * current D M i j ξ η x := by
  have hx : Smooth R ((timeHeat R).T 2 ξ) := smooth_heat (spectrum R) zero_lt_two ξ
  have hy : Smooth R ((timeHeat R).T 2 η) := smooth_heat (spectrum R) zero_lt_two η
  rw [Source.stress, PointMatrix.field_spacetime _ _ hx hy]
  simp_rw [current_wave]

theorem heat_conserved (j : Fin 3) (f : 𝓢(Point 2, ℂ)) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T 2 ξ, D.stress M 0 j (test 0 f) ((timeHeat R).T 2 η)⟫_ℂ =
      ∑ k : Fin 2, ⟪(timeHeat R).T 2 ξ,
        D.stress M k.succ j (test k.succ f) ((timeHeat R).T 2 η)⟫_ℂ := by
  simp_rw [heat_matrix D M, parts D M]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun k _ =>
    derivative_integrable D M k.succ j ξ η f k.succ)]
  simp_rw [current_conserved D M j ξ η, Finset.mul_sum]

end StressTensor.IsingIII.RealTime.Conservation
end
