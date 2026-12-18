module

public import StressTensor.Moving
public import StressTensor.Reflection.Gram

/-! Physical translations of separated mixed words in the time direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open scoped Topology

theorem translate_separated {k m : ℕ} {x : Config 2 k} {y : Config 2 m} (hs : IsSeparated x y)
    (v : Point 2) : IsSeparated (fun i => x i + v) (fun i => y i + v) := by
  obtain ⟨hx, hy, he⟩ := separated_iff.mp hs
  exact separated_iff.mpr ⟨fun _ _ h => hx (add_right_cancel h),
    fun _ _ h => hy (add_right_cancel h), fun i j h => he i j (add_right_cancel h)⟩

/-- Translate a positive word by nonnegative physical time, preserving both
species, their labels, and every tensor polarization. -/
def shift (w : PositiveWord) (t : ℝ) (ht : 0 ≤ t) : PositiveWord where
  k := w.k
  m := w.m
  x i := w.x i + Pi.single 0 t
  y j := w.y j + Pi.single 0 t
  polarization := w.polarization
  separated := translate_separated w.separated _
  stressTime i := by simpa using add_pos_of_pos_of_nonneg (w.stressTime i) ht
  magneticTime j := by simpa using add_pos_of_pos_of_nonneg (w.magneticTime j) ht

@[simp] theorem shift_zero (w : PositiveWord) : shift w 0 le_rfl = w := by
  simp [shift]

end StressTensor.Pointwise
end
