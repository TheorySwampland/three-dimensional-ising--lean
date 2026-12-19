module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Basic
public import StressTensor.IsingIII.RealTime.Conservation.Main

/-! The conformal current on the original smooth magnetic domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.RealTime
open Current (Test)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {ξ : GNS.space R}

/-- Fixing a smooth input vector gives a vector-valued tempered distribution. -/
def stressCurrent (hξ : Smooth R ξ) (X : Point 2 → Fin 3 → ℂ) (i : Fin 3) :
    Test →L[ℂ] GNS.space R :=
  ∑ j, ((D.matrix M i j).test hξ).comp (weight X j)

theorem stressCurrent_apply (hξ : Smooth R ξ) (X : Point 2 → Fin 3 → ℂ)
    (i : Fin 3) (f : Test) :
    stressCurrent D M hξ X i f = ∑ j, D.stress M i j (weight X j f) ξ := by
  rw [stressCurrent, sum_apply]
  rfl

theorem stressCurrent_smooth (hξ : Smooth R ξ) (X : Point 2 → Fin 3 → ℂ)
    (i : Fin 3) (f : Test) : Smooth R (stressCurrent D M hξ X i f) := by
  rw [stressCurrent_apply]
  exact (domain R).sum_mem fun j _ => D.stress_smooth M i j _ hξ

theorem stressCurrent_eq_current (hξ : Smooth R ξ) (X : Point 2 → Fin 3 → ℂ)
    (i : Fin 3) (f : Test) :
    stressCurrent D M hξ X i f =
      current (fun k j => ((D.matrix M k j).test hξ).toLinearMap) X i f := by
  rw [stressCurrent_apply, current_apply]
  rfl

/-- Conservation on the full smooth domain, for arbitrary complex Schwartz tests. -/
theorem stress_conserved (hξ : Smooth R ξ)
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) (f : Test) :
    stressCurrent D M hξ X 0 (Current.partial 0 f) =
      ∑ k : Fin 2, stressCurrent D M hξ X k.succ (Current.partial k.succ f) := by
  simp_rw [stressCurrent_eq_current]
  exact current_conserved (fun i j => ((D.matrix M i j).test hξ).toLinearMap)
    (fun i j g => Conservation.symmetric D M i j g hξ)
    (fun g => Conservation.traceless D M g hξ)
    (fun j g => Conservation.conserved D M j g hξ) X hX hK f

/-- Matrix elements with an unrestricted output vector. -/
def matrixCurrent (η : GNS.space R) (hξ : Smooth R ξ) (X : Point 2 → Fin 3 → ℂ) :
    Current.Functional :=
  fun i => ((innerSL ℂ η).comp (stressCurrent D M hξ X i)).toLinearMap

theorem matrixCurrent_apply (η : GNS.space R) (hξ : Smooth R ξ)
    (X : Point 2 → Fin 3 → ℂ) (i : Fin 3) (f : Test) :
    matrixCurrent D M η hξ X i f = ∑ j, ⟪η, D.stress M i j (weight X j f) ξ⟫_ℂ := by
  change ⟪η, stressCurrent D M hξ X i f⟫_ℂ = _
  rw [stressCurrent_apply, inner_sum]

theorem matrix_conserved (η : GNS.space R) (hξ : Smooth R ξ)
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) :
    Current.Conserved (matrixCurrent D M η hξ X) := by
  intro f _
  have h := congrArg (innerSL ℂ η) (stress_conserved D M hξ X hX hK f)
  rw [map_sum] at h
  exact h

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
