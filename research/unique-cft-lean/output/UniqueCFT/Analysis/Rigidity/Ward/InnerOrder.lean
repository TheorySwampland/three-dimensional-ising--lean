module

public import UniqueCFT.Analysis.Rigidity.Ward.Recurrence
public import UniqueCFT.Analysis.Rigidity.Ward.Sandwich
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! Low modes of an individual interior insertion. The incoming
factor has energy three and the outgoing channel has energy f.
The recurrence order is the sum of their nilpotent orders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] E} {C : F →L[ℝ] F}
    {m n : ℕ} {a b r f : ℝ}

theorem Order.orbit (hT : (T-b • 1)^n = 0) (v : E) :
    Order b n (fun k => (T^k) v) := by
  refine Order.recurrence hT fun k => ?_
  rw [pow_succ',mul_apply_eq_comp]

set_option maxHeartbeats 650000 in
theorem Order.sandwich_map (hC : (C-a • 1)^m = 0) (hT : (T-b • 1)^n = 0)
    (L : E →L[ℝ] F) :
    Order (a*b) (m+n) (fun k => (C^k).comp (L.comp (T^k))) := by
  have he : (fun k : ℕ => (C^k).comp (L.comp (T^k))) =
      (fun k : ℕ => (Ward.sandwich C T ^ k) L) := by
    funext k
    exact ContinuousLinearMap.ext fun x => (sandwich_power C T k L x).symm
  rw [he]
  exact Order.orbit (T := Ward.sandwich C T) (b := a*b) (n := m+n)
    (sandwich_sub_pow (L := C) (R := T) (a := a) (b := b) (m := m) (n := n) hC hT) L

theorem Order.inner_map (hC : (C-exp (-f*log r) • 1)^m = 0)
    (hT : (T-exp (3*log r) • 1)^n = 0) (L : E →L[ℝ] F) :
    Order (exp ((3-f)*log r)) (m+n) (fun k => (C^k).comp (L.comp (T^k))) := by
  rw [show (3-f)*log r = -f*log r + 3*log r by ring,Real.exp_add]
  exact Order.sandwich_map hC hT L

theorem Order.sandwich (hC : (C-a • 1)^m = 0) (hT : (T-b • 1)^n = 0)
    (L : E →L[ℝ] F) (v : E) :
    Order (a*b) (m+n) (fun k => (C^k) (L ((T^k) v))) := by
  exact (Order.sandwich_map hC hT L).map (ContinuousLinearMap.apply ℝ F v)

theorem Order.inner (hC : (C-exp (-f*log r) • 1)^m = 0)
    (hT : (T-exp (3*log r) • 1)^n = 0) (L : E →L[ℝ] F) (v : E) :
    Order (exp ((3-f)*log r)) (m+n) (fun k => (C^k) (L ((T^k) v))) := by
  rw [show (3-f)*log r = -f*log r + 3*log r by ring,Real.exp_add]
  exact Order.sandwich hC hT L v

theorem Order.inner_linear [FiniteDimensional ℝ E] (hC : (C-exp (-f*log r) • 1)^m = 0)
    (hT : (T-exp (3*log r) • 1)^n = 0) (L : E →ₗ[ℝ] F) (v : E) :
    Order (exp ((3-f)*log r)) (m+n) (fun k => (C^k) (L ((T^k) v))) :=
  Order.inner hC hT L.toContinuousLinearMap v

end UniqueCFT.Rigidity.Ward
end
