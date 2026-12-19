module

public import StressTensor.IsingIII.Deformation.Basic

/-! Transport disjoint local tests through the inverse homeomorphism.
The positive field multiplier and absolute Jacobian preserve their sign. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Change.Pulls

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {F : Change} {f g u w : RealTest}

theorem support (hu : F.Pulls f u) : tsupport ⇑u ⊆ F.φ.symm ⁻¹' tsupport ⇑f := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage F.φ.symm.continuous)
  intro y hy
  rw [Function.mem_support, hu] at hy
  exact subset_tsupport _ (right_ne_zero_of_mul hy)

theorem compact (hu : F.Pulls f u) (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑u :=
  (F.φ.symm.isCompact_preimage.mpr hf.isCompact).of_isClosed_subset
    (isClosed_tsupport _) hu.support

theorem disjoint (hu : F.Pulls f u) (hw : F.Pulls g w)
    (hfg : Disjoint (tsupport ⇑f) (tsupport ⇑g)) : Disjoint (tsupport ⇑u) (tsupport ⇑w) :=
  Set.disjoint_left.mpr fun _ hy hz =>
    Set.disjoint_left.mp hfg (hu.support hy) (hw.support hz)

theorem nonneg (hu : F.Pulls f u) (hf : ∀ x, 0 ≤ f x) (y : Point 2) : 0 ≤ u y := by
  rw [hu, weight]
  exact mul_nonneg (mul_nonneg (F.positive _).le (abs_nonneg _)) (hf _)

end StressTensor.IsingIII.Deformation.Change.Pulls
