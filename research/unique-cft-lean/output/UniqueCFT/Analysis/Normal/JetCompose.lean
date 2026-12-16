module

public import UniqueCFT.Analysis.Normal.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Directional jets under a real linear inclusion and a real linear
readout. The underlying analytic function is only required on an open
neighborhood of the evaluation point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set
open scoped Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem jet_compose {f : E → F} (L : X →L[𝕜] E) {x : X}
    (ha : AnalyticAt 𝕜 f (L x)) (n : ℕ) (v : Fin n → X) :
    iteratedFDeriv 𝕜 n (f ∘ L) x v =
      iteratedFDeriv 𝕜 n f (L x) (L ∘ v) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let H (y : E) := iteratedFDeriv 𝕜 n f y (L ∘ Fin.tail v)
    have he : (fun y => iteratedFDeriv 𝕜 n (f ∘ L) y (Fin.tail v)) =ᶠ[𝓝 x] H ∘ L := by
      filter_upwards [(L.continuous.tendsto x).eventually ha.eventually_analyticAt] with y hy
      exact ih hy _
    have hfa : AnalyticOnNhd 𝕜 f {L x} := fun z hz => by rw [mem_singleton_iff.mp hz]; exact ha
    have hfb : AnalyticOnNhd 𝕜 (f ∘ L) {x} := fun z hz => by rw [mem_singleton_iff.mp hz]; exact ha.comp (L.analyticAt x)
    have hd : DifferentiableAt 𝕜 H (L x) :=
      (hfa.iteratedFDeriv n _ (mem_singleton _)).differentiableAt.continuousMultilinear_apply_const _
    have hh := (hfb.iteratedFDeriv n _ (mem_singleton _)).differentiableAt
    rw [hh.iteratedFDeriv_succ_apply_left',he.fderiv_eq,
      (hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv,
      (hfa.iteratedFDeriv n _ (mem_singleton _)).differentiableAt.iteratedFDeriv_succ_apply_left']
    rfl

end UniqueCFT.NormalFamily
end
