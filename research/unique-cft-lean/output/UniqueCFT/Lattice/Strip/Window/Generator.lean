module

public import UniqueCFT.Lattice.Strip.Window.ChartAction
public import UniqueCFT.Lattice.Strip.Window.CoreAction
public import UniqueCFT.Lattice.Strip.Window.Word

/-! Scalar realizations of the exterior generators give the commutant
hypothesis for the outer information bound. Only an approximation
estimate on a dense set of scalar observables is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber Matrix QFTModel.Ising3D
open scoped Matrix.Norms.L2Operator

/-- A symmetric contraction acting on the exterior alphabet. -/
structure Generator (W : Type*) [Fintype W] [DecidableEq W] where
  matrix : Matrix W W ℝ
  symm : matrixᵀ = matrix
  bound : ‖matrix‖ ≤ 1

namespace Generator

variable {W D : Type*} [Fintype W] [DecidableEq W]

def multiply (f : W → ℝ) (hf : ∀ w, |f w| ≤ 1) : Generator W where
  matrix := diagonal f
  symm := diagonal_transpose f
  bound := Update.diagonal_norm_le hf

def resample [DecidableEq D] (label : W → D) (g : W → ℝ) : Generator W where
  matrix := Update.projection label g
  symm := Update.transpose label g
  bound := Update.norm_le label g

end Generator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Realization

set_option synthInstance.maxSize 512

variable (L : Realization P ν μ E)

abbrev Alphabet (n : ℕ) := (L.buffer n).Boundary × (L.buffer n).Extra

abbrev Record (n : ℕ) := Pattern (L.buffer n).volume

/-- The two scalar tests are taken on the same finite sample. -/
def Approximates (Y : ∀ n, Generator (L.Alphabet n)) (y : E →L[ℝ] E) : Prop :=
  ∃ D : Set E, Dense D ∧ ∀ a ∈ D, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    ∃ f : L.Record n → L.Record n → ℝ,
      dist ((L.coupled.draw n).lift f) (L.embed a) < η ∧
      dist ((L.coupled.draw n).lift (Update.scalar (L.coupled.chart n) (Y n).matrix f))
        (L.embed (y a)) < η

theorem exterior_words {W : Set (E →L[ℝ] E)}
    (h : ∀ y ∈ W, ∃ Y, L.Approximates Y y) : Kosaki.ExteriorWords L.compare W := by
  intro y hy
  obtain ⟨Y, D, hd, hg⟩ := h y hy
  let V (n : ℕ) := Pattern (P n).first × Pattern (P n).second
  let T (n : ℕ) := actExterior (V n) (Y n).matrix
  have ht : StrongAction (StrongApproximation L.compare) T y := by
    apply action_of_dense L.coupled.coupling hd
      (fun n => (actExterior_norm_le _ _).trans (Y n).bound)
    intro a ha η hη
    filter_upwards [hg a ha η hη] with n hn
    obtain ⟨f, hf, hu⟩ := hn
    refine ⟨Update.encode (L.coupled.chart n) f, ?_, hu⟩
    change dist ((L.coupled.draw n).lift
      ((L.coupled.chart n).read (Update.encode (L.coupled.chart n) f))) (L.embed a) < η
    rwa [Update.read_encode]
  refine ⟨T, ht, adjoint_action L.coupled.coupling ht ?_, .of_forall ?_⟩
  · intro n
    rw [show T n = actExterior (V n) (Y n).matrix from rfl,
      actExterior_adjoint, (Y n).symm]
  · exact fun n X => actExterior_act (Y n).matrix X

end Realization

end UniqueCFT.StripWindow
end
