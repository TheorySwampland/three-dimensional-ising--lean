module

public import UniqueCFT.Lattice.Transfer.DiskPrediction

/-! Remote cylinders suffice for coupled tests of two events. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

theorem zero_of_remote {μ : FieldLaw} {s : Set TemperedField} (hs : MeasurableSet s)
    {W : Set (Point 2)} {y : Lp ℝ 2 μ.toMeasure}
    (h : ∀ g ∈ cylinderSet μ W,
      (∫ ξ, y ξ * (s.indicator (fun _ => (1:ℝ)) ξ * g ξ) ∂μ.toMeasure) = 0)
    (t : Set TemperedField) (ht : MeasurableSet[Coupling.localField W] t) :
    (∫ ξ in s ∩ t, y ξ ∂μ.toMeasure) = 0 := by
  let Y := ((Lp.memLp y).indicator hs.nullMeasurableSet).toLp _
  have hY : Y =ᵐ[μ.toMeasure] s.indicator (⇑y) := ((Lp.memLp y).indicator hs.nullMeasurableSet).coeFn_toLp
  have ht' := Coupling.localField_le W t ht
  let T := indicatorConstLp 2 ht' (measure_ne_top μ.toMeasure t) (1 : ℝ)
  have hT : T =ᵐ[μ.toMeasure] t.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hz : ∀ g ∈ cylinderSet μ W, ⟪Y, g⟫ = 0 := by
    intro g hg
    rw [L2.inner_def, ← h g hg]
    refine integral_congr_ae ?_
    filter_upwards [hY] with ξ hξ
    by_cases hi : ξ ∈ s <;> simp [hξ, hi, mul_comm]
  have hcl : T ∈ closure (cylinderSet μ W) :=
    local_cylinder_dense μ W (mem_lpMeas_indicatorConstLp (Coupling.localField_le W) ht _)
  have H : ⟪Y, T⟫ = 0 := closure_minimal (t := {g | ⟪Y, g⟫ = 0}) (fun g hg => hz g hg)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hcl
  rw [← H, ← integral_indicator (hs.inter ht'), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hY, hT] with ξ hξ hξ'
  by_cases hi : ξ ∈ s <;> by_cases hj : ξ ∈ t <;>
    simp [hξ, hξ', hi, hj, Set.indicator]

end StressTensor.Kernel
end
