module

public import UniqueCFT.Lattice.Report.Lift.Definition
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Instrument perturbations have zero row sums and preserve spin
reversal. We keep actual bounded local representatives so the finite
update can be evaluated and differentiated pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D Coupling

variable {ν : CriticalState} {p : NormalizationTest}

structure Direction (P : Protocol ν p) (i : P.menu.I) where
  val : P.menu.A → TemperedField → ℝ
  localAt : ∀ y, Measurable[localField (Metric.ball 0 (P.menu.radius i))] (val y)
  bounded : ∃ C : ℝ, ∀ y X, |val y X| ≤ C
  zero : ∀ X, ∑ y, val y X = 0
  flip : ∀ y X, val (P.menu.flip y) (-X) = val y X

namespace Direction

variable {P : Protocol ν p} {i : P.menu.I} (L : Direction P i)
    (μ : FieldLaw) (y : P.menu.A)

theorem measurable : Measurable (L.val y) :=
  (L.localAt y).mono (localField_le _) le_rfl

theorem mem : MemLp (L.val y) 2 μ.toMeasure := by
  obtain ⟨C,hC⟩ := L.bounded
  exact MemLp.of_bound (L.measurable y).aestronglyMeasurable C
    (.of_forall fun X => (Real.norm_eq_abs _).trans_le (hC y X))

def vector : Lp ℝ 2 μ.toMeasure := (L.mem μ y).toLp (L.val y)

theorem vector_ae : L.vector μ y =ᵐ[μ.toMeasure] L.val y :=
  (L.mem μ y).coeFn_toLp

end Direction
end UniqueCFT.Report.Lift
end
