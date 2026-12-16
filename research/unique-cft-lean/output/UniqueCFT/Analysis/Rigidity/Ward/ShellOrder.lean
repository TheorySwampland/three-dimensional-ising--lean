module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellTest
public import UniqueCFT.Analysis.Rigidity.Ward.Recurrence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact discrete scaling and the normalized difference operator
survive averaging against either of the two annular weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.ShellTest

open Set MeasureTheory

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {w : Position → ℝ} {q r : ℝ} {m : ℕ} {g : Position → V} {T : V →L[ℝ] V}

theorem recurrence (hw : ShellTest w) (hr : r ≠ 0)
    (hs : ∀ z, z ≠ 0 → g (r • z) = T (g z)) (hg : ContinuousOn g {z | z ≠ 0}) (n : ℕ) :
    (∫ z, w z • g (r^(n+1) • z)) = T (∫ z, w z • g (r^n • z)) := by
  have hi := hw.integrable (hw.scaled (pow_ne_zero n hr) hg)
  rw [← T.integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · simp [hz,hw.zero]
  dsimp only
  rw [pow_succ',mul_smul,hs _ (smul_ne_zero (pow_ne_zero _ hr) hz),map_smul]

theorem order (hw : ShellTest w) (hr : r ≠ 0)
    (hT : (T - q • (1 : V →L[ℝ] V))^m = 0)
    (hs : ∀ z, z ≠ 0 → g (r • z) = T (g z)) (hg : ContinuousOn g {z | z ≠ 0})
    (L : V →L[ℝ] W) (d : ℕ) :
    Order (r^d*q) m (fun n => (r^n)^d • ∫ z, w z • L (g (r^n • z))) := by
  let u (n : ℕ) := ∫ z, w z • g (r^n • z)
  have hu : Order q m u := Order.recurrence hT (hw.recurrence hr hs hg)
  have he (n : ℕ) : (∫ z, w z • L (g (r^n • z))) = L (u n) := by
    have hi := hw.integrable (hw.scaled (pow_ne_zero n hr) hg)
    rw [show u n = ∫ z, w z • g (r^n • z) from rfl,← L.integral_comp_comm hi]
    simp only [map_smul]
  simpa only [he,← pow_mul,mul_comm d,Function.comp_apply] using! (hu.map L).weight (r^d)

theorem removed {ι : Type*} {I : Finset ι} {a : ι → ℝ} {b : ι → ℕ} {l : List ℝ}
    {i : ι} (hw : ShellTest w) (hr : r ≠ 0)
    (hT : (T - q • (1 : V →L[ℝ] V))^m = 0)
    (hs : ∀ z, z ≠ 0 → g (r • z) = T (g z)) (hg : ContinuousOn g {z | z ≠ 0})
    (L : V →L[ℝ] W) (d : ℕ) (h : Window I a b l) (hi : i ∈ I)
    (ha : r^d*q = a i) (hb : m ≤ b i) :
    average l (fun n => (r^n)^d • ∫ z, w z • L (g (r^n • z))) = 0 :=
  h.removed hi (ha ▸ (hw.order hr hT hs hg L d).mono hb)

end UniqueCFT.Rigidity.Ward.ShellTest
end
