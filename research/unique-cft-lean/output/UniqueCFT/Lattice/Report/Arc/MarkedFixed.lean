module

public import UniqueCFT.Lattice.Report.Arc.MarkedLeg

/-! A density fixed by the volume-corrected transfer lies in the
kernel of its logarithmic generator, at every truncation order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Arc Rigidity.Ward

theorem generator_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E →L[ℝ] E} {v : E} (h : U v = v) (τ : ℝ) (m : ℕ) :
    generator τ m U v = 0 := by
  have he (i : ℕ) : ((1-U)^(i+1)) v = 0 := by
    rw [pow_succ,mul_apply_eq_comp,sub_apply,one_apply_eq_self,h,sub_self,map_zero]
  simp only [generator,logStep,primitive,smul_apply,neg_apply,sum_apply,he,smul_zero,
    Finset.sum_const_zero,neg_zero]

theorem marked_fixed {A H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {n : ℕ} {C : Module.End A (Mark A H)} {v : Mark A H}
    (h : v = (n:A)^3 • C v) (m : ℕ) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    generator (Real.log n) m (markedStep (n:ℝ) C) v = 0 := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  apply generator_fixed
  change (n:ℝ)^3 • C v = v
  rw [←algebraMap_smul A,map_pow,map_natCast]
  exact h.symm

end UniqueCFT.Report.Arc
end
