module

public import UniqueCFT.Lattice.Report.Lift.TableShift
import Mathlib.Tactic.Abel

/-! Correlations of translated readings on the full table depend only
on the difference of the translation sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory

variable {A : Type} [MeasurableSpace A]

def tableEquiv (i : Site) : (Site → A) ≃ᵐ (Site → A) where
  toFun := Projection.shift i
  invFun := Projection.shift (-i)
  left_inv x := funext fun j => congrArg x (by abel)
  right_inv x := funext fun j => congrArg x (by abel)
  measurable_toFun := measurable_table_shift i
  measurable_invFun := measurable_table_shift (-i)

variable [Fintype A] [MeasurableSingletonClass A] {K : Kernel A} {R : ℝ}
    {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}

theorem integral_table_shift_pair (hμ : IsSubsequentialScalingLimit ν p m μ) (hL : Local K R)
    (F G : (Site → A) → ℝ) (i j : Site) :
    (∫ x, F (Projection.shift i x) * G (Projection.shift j x) ∂table μ hL) =
      ∫ x, F x * G (Projection.shift (j-i) x) ∂table μ hL := by
  have hm : MeasurePreserving (tableEquiv i) (table μ hL) (table μ hL) := table_shift hμ hL i
  have he (x : Site → A) : Projection.shift (j-i) (tableEquiv i x) = Projection.shift j x := by
    funext l
    exact congrArg x (show i+(j-i+l) = j+l by abel)
  refine Eq.trans ?_ (hm.integral_comp' (fun x => F x * G (Projection.shift (j-i) x)))
  exact integral_congr_ae (.of_forall fun x => congrArg (F (Projection.shift i x) * ·)
    (congrArg G (he x).symm))

end UniqueCFT.Report.Lift
end
