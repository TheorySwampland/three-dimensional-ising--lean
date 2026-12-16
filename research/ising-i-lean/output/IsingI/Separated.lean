module

public import IsingI.Window.Transfer
public import IsingI.OrderedTests
import NonGaussianQFT.Connected

/-! The strict sign is visible away from all collision diagonals.
Here the connected moment uses the set-partition convention. -/

@[expose] public section
noncomputable section
namespace IsingI.NonGaussianLimit

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2}

theorem not_gaussian (h : NonGaussianLimit ν a z μ R) (p : NormalizationTest)
    (m : ℝ) (v : NNReal) :
    μ.toMeasure.map (fun ω : TemperedField => ω p.test) ≠ ProbabilityTheory.gaussianReal m v :=
  non_gaussian_at_test h.centered h.negative p m v

theorem connected_negative (h : NonGaussianLimit ν a z μ R) (f : Fin 4 → RealTest)
    (hf : ∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) : connectedMoment μ f < 0 := by
  have he : connectedMoment μ f = mixedMoment μ f -
      mixedMoment μ ![f 0, f 1] * mixedMoment μ ![f 2, f 3] -
      mixedMoment μ ![f 0, f 2] * mixedMoment μ ![f 1, f 3] -
      mixedMoment μ ![f 0, f 3] * mixedMoment μ ![f 1, f 2] :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.connectedMoment_four μ h.centered f
  rw [he]
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    centeredFourthCumulant, wickSum, ← sub_sub] using h.negative f hf

/-- A separated witness at exactly fourth order for this very field law. -/
theorem separated_fourth (h : NonGaussianLimit ν a z μ R) :
    ∃ f : Fin 4 → RealTest, (∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) ∧
      (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) ∧
      (∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0) ∧
      Pairwise (fun i j => Disjoint (tsupport (f i : Point 2 → ℝ))
        (tsupport (f j : Point 2 → ℝ))) ∧ connectedMoment μ f < 0 := by
  obtain ⟨f, hf, hc, hp, hord⟩ := exists_ordered_tests
  refine ⟨f, hf, hc, hp, ?_, h.connected_negative f hf⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (lt_irrefl _) (hord i j hlt x x hi hj)
  · exact (lt_irrefl _) (hord j i hgt x x hj hi)

theorem separated (h : NonGaussianLimit ν a z μ R) : HasSeparatedConnectedMoment μ := by
  obtain ⟨f, _, _, _, hd, hn⟩ := h.separated_fourth
  exact ⟨4, f, by decide, hd, hn.ne⟩

end IsingI.NonGaussianLimit
end
