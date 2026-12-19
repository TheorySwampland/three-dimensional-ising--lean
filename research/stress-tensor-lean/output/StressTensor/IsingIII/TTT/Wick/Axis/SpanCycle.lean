module

public import StressTensor.IsingIII.TTT.Wick.Axis.Span

/-! The scalar and Majorana cycles expand separately in each symmetric
trace-free polarization, including both orientations of the fermion loop. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

namespace Expands

theorem scalar_test (f : Word → Word → ℝ) : Expands (fun A => scalarVertex A f) := by
  unfold scalarVertex
  exact sum fun i => sum fun j => (entry i j).mul_const _

theorem scalar_input (B : Tensor) {F : Tensor → Word → Word → ℝ}
    (h : ∀ a a', Expands (fun A => F A a a')) :
    Expands (fun A => scalarVertex B (F A)) := by
  unfold scalarVertex
  refine Expands.sum fun i => Expands.sum fun j => Expands.const_mul _ ?_
  exact ((h [i] [j]).const_mul _).sub (((h [i,j] []).add (h [] [i,j])).div_const _)

theorem spin_test (f : SpinMatrix → Word → Word → ℝ) : Expands (fun A => spinVertex A f) := by
  unfold spinVertex
  exact sum fun i => sum fun j => ((entry i j).div_const _).mul_const _

theorem spin_input (B : Tensor) {F : Tensor → SpinMatrix → Word → Word → ℝ}
    (h : ∀ U a a', Expands (fun A => F A U a a')) :
    Expands (fun A => spinVertex B (F A)) := by
  unfold spinVertex
  refine Expands.sum fun i => Expands.sum fun j => Expands.const_mul _ ?_
  exact (h _ [j] []).sub (h _ [] [j])

end Expands

open Expands

theorem scalarPair_span (x y : Point 2) : PairSpan (scalarPair x y) := by
  unfold scalarPair
  refine ⟨fun B => ?_, fun A => ?_⟩
  · exact (scalar_test _).const_mul _
  · apply Expands.const_mul
    apply scalar_input
    exact fun _ _ => scalar_test _

theorem scalarTriple_span (x y z : Point 2) : TripleSpan (scalarTriple x y z) := by
  unfold scalarTriple
  refine ⟨fun B C => ?_, fun A C => ?_, fun A B => ?_⟩
  · exact (scalar_test _).const_mul _
  · apply Expands.const_mul
    apply scalar_input
    exact fun _ _ => scalar_test _
  · apply Expands.const_mul
    apply scalar_input
    intro _ _
    apply scalar_input
    exact fun _ _ => scalar_test _

theorem majoranaPair_span (x y : Point 2) : PairSpan (majoranaPair x y) := by
  unfold majoranaPair
  refine ⟨fun B => ?_, fun A => ?_⟩
  · exact (spin_test _).const_mul _
  · apply Expands.const_mul
    apply spin_input
    exact fun _ _ _ => spin_test _

theorem orientedTriple_span (x y z : Point 2) : TripleSpan (orientedTriple x y z) := by
  unfold orientedTriple
  refine ⟨fun B C => ?_, fun A C => ?_, fun A B => ?_⟩
  · exact spin_test _
  · apply spin_input
    exact fun _ _ _ => spin_test _
  · apply spin_input
    intro _ _ _
    apply spin_input
    exact fun _ _ _ => spin_test _

theorem majoranaTriple_span (x y z : Point 2) : TripleSpan (majoranaTriple x y z) := by
  unfold majoranaTriple
  obtain ⟨h₁,h₂,h₃⟩ := orientedTriple_span x y z
  obtain ⟨g₁,g₂,g₃⟩ := orientedTriple_span x z y
  exact ⟨fun B C => ((h₁ B C).add (g₁ C B)).const_mul _,
    fun A C => ((h₂ A C).add (g₃ A C)).const_mul _,
    fun A B => ((h₃ A B).add (g₂ A B)).const_mul _⟩

end StressTensor.IsingIII.TTT.Wick
end
