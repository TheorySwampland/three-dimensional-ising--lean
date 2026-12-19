module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Differentiation of a kernel while varying just one coordinate of a
configuration. The new direction occupies the first Fréchet slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter QFTInfra.Foundation
open scoped Topology ContDiff

variable {k m : ℕ} {K : Config 2 k → ℝ} {y : Config 2 k}

private theorem update_line (y : Config 2 k) (j : Fin k) (x v : Point 2) (t : ℝ) :
    Function.update y j (x + t • v) = Function.update y j x + t • (Pi.single j v : Config 2 k) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  simp [hi]

/-- A finite order of differentiability holds throughout a neighborhood.
The size of that neighborhood may depend on the desired order. -/
theorem coordinate_deriv_near (j : Fin k) (hc : ContDiffAt ℝ ∞ K y) (c : ℝ)
    (v : Fin (m + 1) → Point 2) :
    ∀ᶠ x in 𝓝 (y j), HasLineDerivAt ℝ
      (fun z => c * iteratedFDeriv ℝ m K (Function.update y j z)
        (fun i => Pi.single j (v i.succ)))
      (c * iteratedFDeriv ℝ (m + 1) K (Function.update y j x) (fun i => Pi.single j (v i)))
      x (v 0) := by
  have hcont : Continuous (fun x => Function.update y j x) :=
    continuous_const.update j continuous_id
  have ht : Tendsto (fun x => Function.update y j x) (𝓝 (y j)) (𝓝 y) := by
    simpa only [Function.update_eq_self] using hcont.tendsto (y j)
  have hf : ContDiffAt ℝ (↑(m + 1 : ℕ)) K y := hc.of_le (by simp)
  filter_upwards [ht.eventually (hf.eventually (by simp))] with x hx
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m K) (Function.update y j x) :=
    hx.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr m.lt_succ_self)
  let w : Fin (m + 1) → Config 2 k := fun i => Pi.single j (v i)
  have hl : HasLineDerivAt ℝ (fun p => iteratedFDeriv ℝ m K p (Fin.tail w))
      (iteratedFDeriv ℝ (m + 1) K (Function.update y j x) w) (Function.update y j x) (w 0) :=
    (hd.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail w)).hasLineDerivAt (w 0)
  rw [HasLineDerivAt] at hl ⊢
  simp only [update_line]
  exact hl.const_mul c

end StressTensor.IsingIII.EvenCurrent
end
