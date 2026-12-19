module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Generator
public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Basic

/-! Adjointness and tensor conservation on the whole joint domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (JointField)
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {τ : JointField.TensorLabel 2 Λ}

theorem weight_window_real (k : Fin 10) (j : Fin 3) (h : Current.Time) (η : Current.Space) :
    JointField.conjugate (weight (realBasis k) j (Current.window h η)) =
      weight (realBasis k) j (Current.window h η) := by
  refine SchwartzMap.ext fun x => ?_
  change conj (weight (realBasis k) j (Current.window h η) x) = _
  simp only [weight_apply (realBasis_temperate k), realBasis, Current.window_apply,
    map_mul, Complex.conj_ofReal]

/-- Real windows yield a symmetric operator on the common invariant domain. -/
theorem charge_paired (hr : Y.IsRegular) (hτ : ∀ i j, Y.adjoint (τ i j) = τ i j)
    (k : Fin 10) (h : Current.Time) (η : Current.Space) :
    Paired (charge Y τ k h η) (charge Y τ k h η) := by
  intro x y
  simp only [charge_eq_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha := hr.adjoint (τ 0 j) (weight (realBasis k) j (Current.window h η)) x y
  rw [hτ, weight_window_real] at ha
  exact ha.symm

/-- Promote the vector identities for the joint tensor to identities of
endomorphisms before contracting with the conformal field. -/
theorem tensor_conserved (hc : Y.ConservedTensor τ)
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) (f : Current.Test) :
    current (fun i j => Y.act (τ i j)) X 0 (Current.partial 0 f) =
      ∑ b : Fin 2, current (fun i j => Y.act (τ i j)) X b.succ (Current.partial b.succ f) := by
  refine current_conserved (fun i j => Y.act (τ i j))
    (fun i j g => LinearMap.ext (hc.symmetric i j g)) ?_ ?_ X hX hK f
  · intro g
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    exact hc.traceless g x
  · intro j g
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    exact hc.conserved j g x

theorem realBasis_conserved (hc : Y.ConservedTensor τ) (k : Fin 10) (f : Current.Test) :
    current (fun i j => Y.act (τ i j)) (realBasis k) 0 (Current.partial 0 f) =
      ∑ b : Fin 2, current (fun i j => Y.act (τ i j)) (realBasis k) b.succ
        (Current.partial b.succ f) :=
  tensor_conserved hc _ (realBasis_temperate k) (realBasis_killing k) f

#check @weight_window_real
#print axioms weight_window_real
#check @charge_paired
#print axioms charge_paired
#check @tensor_conserved
#print axioms tensor_conserved
#check @realBasis_conserved
#print axioms realBasis_conserved

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
