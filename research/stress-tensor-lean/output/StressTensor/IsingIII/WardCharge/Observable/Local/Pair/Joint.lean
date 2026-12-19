module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Weight
public import QFTInfra.WightmanAxiom.CovariantTensor

/-! A mixed stress commutator evaluated on arbitrary joint tests.
The left vector is unrestricted, and every spectator test may be complex. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped SchwartzMap InnerProductSpace

variable {m n : ℕ}

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hW : Y.Represents W) (τ : JointField.TensorLabel 2 Λ)
    (ξ : H) (l : Fin n → Λ) (i : Fin n) (f : Fin n → Current.Test)
    (X : Point 2 → Fin 3 → ℂ)

/-- The two branches correspond to the stress field immediately before
or after the marked letter in the underlying word. -/
def branch (b : Bool) (a : Λ) : Current.PairTest →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp
    ((distribution hY hW ((slot b i).insertNth a l)).comp (lift b i f))

theorem branch_apply (b : Bool) (a : Λ) (G : Current.PairTest) :
    branch hY hW ξ l i f b a G =
      ⟪ξ, distribution hY hW ((slot b i).insertNth a l) (lift b i f G)⟫_ℂ := rfl

theorem branch_product (b : Bool) (a : Λ) (p q : Current.Test) :
    branch hY hW ξ l i f b a (SCV.schwartzExternalProduct p q) =
      ⟪ξ, Y.wordVector ((slot b i).insertNth a l)
        ((slot b i).insertNth q (Function.update f i p))⟫_ℂ := by
  rw [branch_apply, lift_product, distribution_word hY hW _ _ _
    (SchwartzMap.productTensor_apply _)]

def jointCLM (k : Fin 3) : Current.PairTest →L[ℂ] ℂ :=
  ∑ j, (branch hY hW ξ l i f false (τ k j) -
    branch hY hW ξ l i f true (τ k j)).comp (weight X j)

/-- The commutator is taken in the order stress times field minus field
times stress, before multiplication by the imaginary unit. -/
def joint : Current.JointFunctional :=
  fun k => (jointCLM hY hW τ ξ l i f X k).toLinearMap

theorem jointCLM_apply (k : Fin 3) (G : Current.PairTest) :
    jointCLM hY hW τ ξ l i f X k G = joint hY hW τ ξ l i f X k G := rfl

theorem joint_eq_sum (k : Fin 3) (G : Current.PairTest) :
    joint hY hW τ ξ l i f X k G = ∑ j,
      (branch hY hW ξ l i f false (τ k j) (weight X j G) -
        branch hY hW ξ l i f true (τ k j) (weight X j G)) := by
  rw [← jointCLM_apply, jointCLM, sum_apply]
  rfl

theorem joint_apply (k : Fin 3) (G : Current.PairTest) :
    joint hY hW τ ξ l i f X k G = ∑ j,
      ⟪ξ, distribution hY hW ((slot false i).insertNth (τ k j) l)
          (lift false i f (weight X j G)) -
        distribution hY hW ((slot true i).insertNth (τ k j) l)
          (lift true i f (weight X j G))⟫_ℂ := by
  simp only [joint_eq_sum, branch_apply, inner_sub_right]

end StressTensor.IsingIII.WardCharge.Observable.Local.Pair
end
