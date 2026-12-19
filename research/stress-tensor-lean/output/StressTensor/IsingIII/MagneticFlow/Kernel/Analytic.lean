module

public import UniqueCFT.Conformal.Tube.Ordered
public import UniqueCFT.Conformal.Tube.Boundary
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Continuation and first derivatives on separated configurations -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.MagneticFlow.Kernel

open Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom UniqueCFT
open scoped Topology

/-- Vanishing on the positive ordered chamber propagates to every
configuration of distinct points, including ties of the time coordinates. -/
theorem continue_zero {n : ℕ} (f : Config 2 n → ℂ)
    (ha : ∀ x, Function.Injective x → AnalyticAt ℝ f x)
    (he : ∀ x ∈ orderedPositiveTimeRegion 2 n, f x = 0)
    (x : Config 2 n) (hx : Function.Injective x) : f x = 0 := by
  obtain ⟨y, hy⟩ := Tube.ordered_nonempty n
  have hg : f =ᶠ[𝓝 y] 0 := ((Tube.ordered_open n).eventually_mem hy).mono he
  have h : AnalyticOnNhd ℝ f {z | Function.Injective z} := ha
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_distinct_config n) (Tube.ordered_injective hy) hg hx

/-- Varying the first insertion and holding the tail fixed differentiates
in the corresponding single configuration coordinate. -/
theorem partial_cons {n : ℕ} {f : Config 2 (n+1) → ℂ} {x : Config 2 n} {u : Point 2}
    (hf : AnalyticAt ℝ f (Fin.cons u x)) (i : Fin 3) :
    fderiv ℝ (fun v => f (Fin.cons v x)) u (Pi.single i 1) =
      fderiv ℝ f (Fin.cons u x) (Tube.basis 0 i) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Point 2) 0
  have hd : HasFDerivAt (fun v : Point 2 => Fin.cons v x) L u := by
    have he : (fun v : Point 2 => Fin.cons v x) = fun v => L v + Fin.cons 0 x := by
      funext v j
      cases j using Fin.cases <;> simp [L]
    rw [he]
    exact L.hasFDerivAt.add_const _
  exact DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.comp u hd).fderiv (Pi.single i 1)

/-- Taking a derivative in a fixed direction preserves real analyticity. -/
theorem analytic_partial {n : ℕ} {f : Config 2 n → ℂ} {x : Config 2 n}
    (hf : AnalyticAt ℝ f x) (v : Config 2 n) :
    AnalyticAt ℝ (fun y => fderiv ℝ f y v) x :=
  ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp hf.fderiv

end StressTensor.IsingIII.MagneticFlow.Kernel
end
