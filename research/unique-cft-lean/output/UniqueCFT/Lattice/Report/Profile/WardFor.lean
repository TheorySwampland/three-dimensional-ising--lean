module

public import UniqueCFT.Lattice.Report.Profile.PairReciprocity

/-! The finite-dimensional Ward equation for any number of separated
marks. Increasing the polynomial logarithm order beyond the nilpotence
index leaves the generator unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Ward Rigidity.Arc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module A E] [Module ℝ E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]

def WardFor (t : ℝ) (m : ℕ) (U : Module.End A E) (K : Kernel ι E A) : Prop :=
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup A
  let _ := inducedSpace A
  WardLaw (generator t m (U.restrictScalars ℝ).toContinuousLinearMap) K

theorem WardFor.pair {t : ℝ} {m : ℕ} {U : Module.End A E} {K : Kernel (Fin 2) E A}
    (h : WardFor t m U K) : WardStep t m U K := h

theorem WardFor.succ {t : ℝ} {m : ℕ} {U : Module.End A E} {K : Kernel ι E A}
    (h : WardFor t m U K) (hn : (U-1)^m = 0) : WardFor t (m+1) U K := by
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup A
  let _ := inducedSpace A
  let R := (U.restrictScalars ℝ).toContinuousLinearMap
  have hp (j : ℕ) (x : E) : ((R-1)^j) x = ((U-1)^j) x := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  have hz : (R-1)^m = 0 := by
    ext x
    rw [hp,hn,LinearMap.zero_apply,zero_apply]
  have he : generator t (m+1) R = generator t m R := by
    have hv : (1-R)^(m+1) = 0 := by rw [← neg_sub,neg_pow,pow_succ (R-1) m,hz,zero_mul,mul_zero]
    rw [generator,generator,logStep,logStep,primitive,primitive,
      Finset.sum_range_succ,hv,smul_zero,add_zero]
  change WardLaw (generator t (m+1) R) K
  rw [he]
  exact h

end UniqueCFT.Report.Profile
end
