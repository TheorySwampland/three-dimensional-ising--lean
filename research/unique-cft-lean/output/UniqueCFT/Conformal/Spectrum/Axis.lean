module

public import UniqueCFT.Field.Spectrum.Continuation
public import UniqueCFT.Conformal.Spectrum.Unique

/-! The one-variable analytic semigroup of a positive-spectrum unitary
group, with time convention U(t) = exp(itH). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Complex
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U)

theorem upper (x : E) : UpperBound (fun z => continuation hU z x) ‖x‖ :=
  ⟨continuation_holomorphic hU x, continuation_continuous hU x,
    fun z _ => continuation_contract hU z x⟩

def groupAxis : TubeAxis E :=
  ⟨continuation hU, upper hU⟩

theorem continuation_zero (x : E) : continuation hU 0 x = x := by
  simpa [U.zero] using continuation_real hU 0 x

theorem continuation_add_real {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : E) :
    continuation hU (z+t) x = continuation hU z (U.U t x) := by
  refine ((upper hU x).shift (show 0 ≤ (t : ℂ).im by simp)).unique
    (upper hU (U.U t x)) (fun r => ?_) hz
  rw [← ofReal_add, continuation_real, continuation_real, U.add,
    ContinuousLinearMap.comp_apply]

theorem continuation_commute {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : E) :
    continuation hU z (U.U t x) = U.U t (continuation hU z x) := by
  refine (upper hU (U.U t x)).unique
    ((upper hU x).map (U.U t) (fun x => (norm_group U t x).le)) (fun r => ?_) hz
  rw [continuation_real, continuation_real, ← ContinuousLinearMap.comp_apply, ← U.add,
    ← ContinuousLinearMap.comp_apply, ← U.add, add_comm]

theorem continuation_add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (x : E) :
    continuation hU (z+w) x = continuation hU z (continuation hU w x) := by
  refine ((upper hU x).shift hw).unique (upper hU (continuation hU w x)) (fun t => ?_) hz
  rw [add_comm, continuation_add_real hU hw, continuation_commute hU hw, continuation_real]

@[simp] theorem continuation_vacuum {x : E} (hv : ∀ t : ℝ, U.U t x = x)
    {z : ℂ} (hz : 0 ≤ z.im) : continuation hU z x = x := by
  have hx : UpperBound (fun _ : ℂ => x) ‖x‖ :=
    ⟨differentiableOn_const _, continuousOn_const, fun _ _ => le_rfl⟩
  exact (upper hU x).unique hx (fun t => (continuation_real hU t x).trans (hv t)) hz

end UniqueCFT.GNS.Spectrum
end
