module

public import StressTensor.IsingIII.RealTime.Conservation.Extension
public import StressTensor.IsingIII.RealTime.Conservation.Parts

/-! Distributional conservation, symmetry and vanishing Minkowski trace
on the smooth domain of the original magnetic Hilbert space. -/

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

theorem current_slice (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :
    current D M i j ξ η x =
      slice D M i j (backward x ξ) (backward x η) (base x) :=
  (slice_zero D M i j (backward x ξ) (backward x η) (foot x)).symm

theorem current_symmetric (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :
    current D M i j ξ η x = current D M j i ξ η x := by
  simp only [current_slice D M, base, slice]
  rw [Divergence.wick_symmetric D M i j (slab_left (foot x)) (slab_right (foot x))]

theorem current_traceless (ξ η : GNS.space R) (x : Point 2) :
    current D M 0 0 ξ η x = ∑ k : Fin 2, current D M k.succ k.succ ξ η x := by
  simp only [current_slice D M, base, slice]
  rw [Divergence.wick_traceless D M (slab_left (foot x)) (slab_right (foot x)),
    sum_apply, inner_sum]

theorem heat_symmetric (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T 2 ξ, D.stress M i j f ((timeHeat R).T 2 η)⟫_ℂ =
      ⟪(timeHeat R).T 2 ξ, D.stress M j i f ((timeHeat R).T 2 η)⟫_ℂ := by
  rw [heat_matrix D M, heat_matrix D M]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (fun w => f x * w) (current_symmetric D M i j ξ η x))

theorem heat_traceless (f : 𝓢(Point 2, ℂ)) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T 2 ξ, D.stress M 0 0 f ((timeHeat R).T 2 η)⟫_ℂ =
      ∑ k : Fin 2, ⟪(timeHeat R).T 2 ξ,
        D.stress M k.succ k.succ f ((timeHeat R).T 2 η)⟫_ℂ := by
  simp_rw [heat_matrix D M]
  rw [← integral_finsetSum _ (fun k _ => current_integrable D M k.succ k.succ ξ η f)]
  simp_rw [current_traceless D M ξ η, Finset.mul_sum]

variable {ξ : GNS.space R}

theorem conserved (j : Fin 3) (f : 𝓢(Point 2, ℂ)) (hξ : Smooth R ξ) :
    D.stress M 0 j (test 0 f) ξ =
      ∑ k : Fin 2, D.stress M k.succ j (test k.succ f) ξ :=
  field_sum_of_heat (D.matrix M 0 j) (test 0 f)
    (fun k : Fin 2 => D.matrix M k.succ j) (fun k => test k.succ f)
    zero_lt_two zero_lt_two (heat_conserved D M j f) hξ

theorem symmetric (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (hξ : Smooth R ξ) :
    D.stress M i j f ξ = D.stress M j i f ξ :=
  field_eq_of_heat (P := D.matrix M i j) (Q := D.matrix M j i) (f := f) (g := f)
    zero_lt_two zero_lt_two (heat_symmetric D M i j f) hξ

theorem traceless (f : 𝓢(Point 2, ℂ)) (hξ : Smooth R ξ) :
    D.stress M 0 0 f ξ = ∑ k : Fin 2, D.stress M k.succ k.succ f ξ :=
  field_sum_of_heat (D.matrix M 0 0) f
    (fun k : Fin 2 => D.matrix M k.succ k.succ) (fun _ => f)
    zero_lt_two zero_lt_two (heat_traceless D M f) hξ

end StressTensor.IsingIII.RealTime.Conservation
end
