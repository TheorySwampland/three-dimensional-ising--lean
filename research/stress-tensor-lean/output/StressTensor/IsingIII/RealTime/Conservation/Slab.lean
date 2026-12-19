module

public import StressTensor.IsingIII.RealTime.Conservation.Axis
public import StressTensor.IsingIII.RealTime.Divergence.Wick
import Mathlib.Tactic.Linarith

/-! Varying the Euclidean insertion time in a fixed slab keeps a
positive unit of heat on both sides of the central stress component. -/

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

def slice (i j : Fin 3) (ξ η : GNS.space R) (q : Point 2) : ℂ :=
  ⟪ξ, Divergence.wick D M (-2) 2 i j q η⟫_ℂ

theorem slab_left (y : Place) : -2 < join 0 y 0 := by simp
theorem slab_right (y : Place) : join 0 y 0 < 2 := by simp

theorem join_time (y : Place) (s : ℝ) :
    join 0 y + s • (Pi.single 0 1 : Point 2) = join s y := by
  funext i
  cases i using Fin.cases
  · simp
  · simp

theorem slice_zero (i j : Fin 3) (ξ η : GNS.space R) (y : Place) :
    slice D M i j ξ η (join 0 y) =
      ⟪ξ, D.gap M y i j zero_lt_two zero_lt_two η⟫_ℂ := by
  rw [slice, Divergence.wick_eq D M i j (slab_left y) (slab_right y), foot_join]
  have hs : join 0 y 0 - -2 = 2 := by simp
  have ht : 2 - join 0 y 0 = 2 := by simp
  exact D.gap_compatible M y i j _ _ _ _ (by rw [hs]) (by rw [ht])

theorem slice_move (i j : Fin 3) (ξ η : GNS.space R) (y : Place)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    slice D M i j ξ η (join s y) =
      ⟪(timeHeat R).T (1+s) ξ, D.gap M y i j one_pos one_pos ((timeHeat R).T (1-s) η)⟫_ℂ := by
  have hl : -2 < join s y 0 := by rw [join_zero]; linarith only [hs.1]
  have hr : join s y 0 < 2 := by rw [join_zero]; linarith only [hs.2]
  have ha₁ : 1 ≤ join s y 0 - -2 := by rw [join_zero]; linarith only [hs.1]
  have ha₂ : 1 ≤ 2 - join s y 0 := by rw [join_zero]; linarith only [hs.2]
  rw [slice, Divergence.wick_eq D M i j hl hr, foot_join,
    D.gap_shorten M y i j _ _ one_pos one_pos ha₁ ha₂, join_zero,
    show s - -2 - 1 = 1+s by ring, show 2-s-1 = 1-s by ring]

theorem slice_time (i j : Fin 3) (ξ η : GNS.space R) (y : Place) :
    HasLineDerivAt ℝ (slice D M i j ξ η) (slope (D.gap M y i j one_pos one_pos) ξ η)
      (join 0 y) (Pi.single 0 1) := by
  unfold HasLineDerivAt
  apply (heat_slope (D.gap M y i j one_pos one_pos) ξ η).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
  rw [join_time, slice_move D M i j ξ η y hs]

theorem slice_direction (i j : Fin 3) (ξ η : GNS.space R) (y : Place) (v : Point 2) :
    HasLineDerivAt ℝ (slice D M i j ξ η)
      (lineDeriv ℝ (slice D M i j ξ η) (join 0 y) v) (join 0 y) v := by
  have hd := Divergence.matrix_wick_deriv D M i j (slab_left y) (slab_right y) v ξ η
  unfold slice
  rwa [hd.lineDeriv]

theorem slice_divergence (j : Fin 3) (ξ η : GNS.space R) (y : Place) :
    Complex.I * lineDeriv ℝ (slice D M 0 j ξ η) (join 0 y) (Pi.single 0 1) +
      (∑ k : Fin 2, lineDeriv ℝ (slice D M k.succ j ξ η) (join 0 y) (Pi.single k.succ 1)) = 0 :=
  Divergence.matrix_wick_divergence D M j (slab_left y) (slab_right y) ξ η

end StressTensor.IsingIII.RealTime.Conservation
end
