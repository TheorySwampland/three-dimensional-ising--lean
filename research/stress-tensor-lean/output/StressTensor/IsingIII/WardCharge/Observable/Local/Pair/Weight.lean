module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Lift
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Basic

/-! Multiplication and differentiation in the stress coordinate of a pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped SchwartzMap InnerProductSpace

variable {m n : ℕ}

variable {X : Point 2 → Fin 3 → ℂ}

/-- The coefficient is a function of the stress position in the original frame. -/
def weight (X : Point 2 → Fin 3 → ℂ) (j : Fin 3) :
    Current.PairTest →L[ℂ] Current.PairTest :=
  SchwartzMap.smulLeftCLM ℂ (fun z : Current.Pair => X z.2 j)

theorem weight_apply (hX : Contract.Temperate X) (j : Fin 3) (G : Current.PairTest)
    (z : Current.Pair) : weight X j G z = X z.2 j * G z :=
  SchwartzMap.smulLeftCLM_apply_apply
    ((hX j).comp (ContinuousLinearMap.snd ℝ (Point 2) (Point 2)).hasTemperateGrowth) G z

theorem lift_weight_apply (hX : Contract.Temperate X) (b : Bool) (i : Fin n)
    (f : Fin n → Current.Test) (j : Fin 3) (G : Current.PairTest) (z : Config 2 (n+1)) :
    lift b i f (weight X j G) z = X (z (slot b i)) j * lift b i f G z := by
  rw [lift_apply, lift_apply, weight_apply hX, mul_left_comm]

theorem weight_product (hX : Contract.Temperate X) (j : Fin 3) (p q : Current.Test) :
    weight X j (SCV.schwartzExternalProduct p q) =
      SCV.schwartzExternalProduct p (Contract.weight X j q) := by
  apply SchwartzMap.ext
  intro z
  rw [weight_apply hX, SCV.schwartzExternalProduct_apply, SCV.schwartzExternalProduct_apply,
    Contract.weight_apply hX, mul_left_comm]

/-- Differentiate the inserted field with the marked point held fixed. -/
def derivative (k : Fin 3) : Current.PairTest →L[ℂ] Current.PairTest :=
  LineDeriv.lineDerivOpCLM ℂ Current.PairTest ((0, Pi.single k 1) : Current.Pair)

theorem derivative_apply (k : Fin 3) (G : Current.PairTest) :
    derivative k G = Current.slotPartial k G := rfl

theorem derivative_product (k : Fin 3) (p q : Current.Test) :
    derivative k (SCV.schwartzExternalProduct p q) =
      SCV.schwartzExternalProduct p (Current.partial k q) := by
  apply SchwartzMap.ext
  intro z
  have hq : LineDifferentiableAt ℝ q z.2 (Pi.single k 1) :=
    (q.differentiable z.2).lineDifferentiableAt
  rw [derivative_apply, Current.slotPartial, SchwartzMap.lineDerivOp_apply,
    SCV.schwartzExternalProduct_apply, Current.partial_apply]
  change deriv (fun t : ℝ => p (z.1 + t • (0 : Point 2)) *
    q (z.2 + t • (Pi.single k 1 : Point 2))) 0 = _
  simp only [smul_zero, add_zero]
  unfold LineDifferentiableAt at hq
  exact (hq.hasDerivAt.const_mul (p z.1)).deriv

end StressTensor.IsingIII.WardCharge.Observable.Local.Pair
end
