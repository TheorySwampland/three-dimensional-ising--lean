module

public import UniqueCFT.Lattice.PlaneRecordRecovery
public import UniqueCFT.Lattice.Strip.Window.Word
public import UniqueCFT.Entropy.MatrixRecordWord

/-!
# Strong words on the actual two-copy spin realization

Measured coordinates are kept in the physical finite alphabet. The
interior recovery uses words preserving those coordinates. The outer
localization only tests commutators with operators respecting them.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open Kosaki Kosaki.Fiber Mutual PulseWord.Algebra
open QFTModel.Ising3D (CriticalState)
open scoped Topology RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    {S T L R : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]

-- A side of the two-copy chart contains six finite pattern alphabets.
set_option synthInstance.maxSize 512

variable (M : Realization P ν μ E)

/-- Strong words whose two matrix parts commute with the spin records. -/
def RecordInterior (e : ∀ n, Pattern (P n).first ≃ S n × L n)
    (f : ∀ n, Pattern (P n).second ≃ T n × R n) (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ (Y Z : ∀ n, Matrix (Pattern (P n).first × Pattern (P n).second)
      (Pattern (P n).first × Pattern (P n).second) ℝ)
    (y z : E →L[ℝ] E) (d c : ℝ),
      (∀ n, readPair (e n) (f n) (Y n) = Y n) ∧ (∀ n, readPair (e n) (f n) (Z n) = Z n) ∧
      StrongSquare M.model (StrongApproximation M.compare) Y y d ∧
      StrongSquare M.model (StrongApproximation M.compare) Z z c ∧
      DensityRecovery M.model (StrongApproximation M.compare) y (inner ℂ Ω (u.joint Ω)).re ∧
      d + c = ‖u.joint Ω‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint y M.vacuum‖ ^ 2 +
        ‖ContinuousLinearMap.adjoint z M.vacuum‖ ^ 2 = ‖u.reference Ω‖ ^ 2

/-- Exterior words may also depend on the classical record, as
certified by `ExteriorWordsOn.of_record`. -/
def RecordExterior (e : ∀ n, Pattern (P n).first ≃ S n × L n)
    (f : ∀ n, Pattern (P n).second ≃ T n × R n) (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  (∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M.model (StrongApproximation M.compare) δ)) ∧
    ∃ W : Set (E →L[ℝ] E), ExteriorWordsOn M.compare W
      (fun n X => readPair (e n) (f n) X = X) ∧ ∀ x ∈ Set.centralizer W,
      Nonempty (ComparisonWords M.model (StrongApproximation M.compare) x M.vacuum Ω A B)

variable {e : ∀ n, Pattern (P n).first ≃ S n × L n}
    {f : ∀ n, Pattern (P n).second ≃ T n × R n}

theorem record_interior_trials (h : M.RecordInterior e f Ω A B) :
    BoundedRecordTrials e f M.table Ω A B := by
  intro u
  obtain ⟨Y,Z,y,z,d,c,hY,hZ,hy,hz,hl,hd,hw⟩ := h u
  have hs := StrongApproximation.pair M.coupled.coupling.contractive
    M.coupled.coupling.asymptotic_inner
  refine ⟨Y, Z, ?_, ?_, hY, hZ, hy.linear M.trace hs hl, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hy.strong.bounded
    exact ⟨K, fun n => (norm_le_fiber (Y n)).trans (hK n)⟩
  · obtain ⟨K, hK⟩ := hz.strong.bounded
    exact ⟨K, fun n => (norm_le_fiber (Z n)).trans (hK n)⟩
  · rw [← hd]
    exact (hy.domain M.trace hs).add (hz.domain M.trace hs)
  · rw [← hw]
    exact (hy.range hs M.strong_vacuum).add (hz.range hs M.strong_vacuum)

theorem record_exterior_trials (h : M.RecordExterior e f Ω A B) :
    RecordOuterTrials e f M.table Ω A B := by
  let : TopologicalSpace.SeparableSpace E := M.separable
  obtain ⟨ha, W, hw, hc⟩ := h
  exact OuterTrialsOn.of_commutant M.trace M.coupled.coupling.contractive
    M.coupled.coupling.asymptotic_inner M.strong_vacuum ha hw hc

end UniqueCFT.StripWindow.Realization
end
