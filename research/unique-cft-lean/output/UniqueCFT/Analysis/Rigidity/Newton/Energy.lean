module

public import UniqueCFT.Analysis.Rigidity.Newton.Engine
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Free

/-! In arbitrary finite-dimensional normed coordinates, the
squared Euclidean norm of a fixed linear realization is analytic.
The contraction and the short path transfer back to the given norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F))

private def linear (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : F ≃L[ℝ] Model F :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

private def energy (u : F) := ‖linear F u‖^2

private theorem analytic_energy (x : F) : AnalyticAt ℝ (energy (F := F)) x := by
  let B : Model F →L[ℝ] Model F →L[ℝ] ℝ := innerSL ℝ
  have he : energy (F := F) = fun y => B (linear F y) (linear F y) :=
    funext fun y => (real_inner_self_eq_norm_sq (linear F y)).symm
  have h := (linear F : F →L[ℝ] Model F).analyticAt x
  rw [he]
  exact (B.analyticAt_bilinear _).comp (h.prod h)

omit [NormedSpace ℝ E] in
private theorem of_energy {f : E → F} (hf : ContinuousAt f 0) (hz : f 0 = 0)
    (h : LocalContraction (fun z => energy (f z))) : LocalContraction (fun z => ‖f z‖) := by
  refine h.of_pairing (fun _ => sq_nonneg _) ((analytic_energy _).continuousAt.comp hf)
    (by simp [energy,hz]) (fun _ => norm_nonneg _) ?_ ?_
  · refine ⟨‖(linear F).symm.toContinuousLinearMap‖,fun x => ?_⟩
    rw [energy,Real.sqrt_sq (norm_nonneg _)]
    have he := (linear F).symm.toContinuousLinearMap.le_opNorm (linear F (f x))
    rwa [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at he
  refine ⟨‖(linear F).toContinuousLinearMap‖,fun x => ?_⟩
  rw [energy,Real.sqrt_sq (norm_nonneg _)]
  exact (linear F).toContinuousLinearMap.le_opNorm _

variable [CompleteSpace E] {A : Set E} {a : E}

theorem Engine.norm_near (e : Engine E) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    {f : E × Pair → F} (hf : AnalyticAt ℝ f (a,0))
    (hz : ∀ᶠ y in 𝓝 a, f (y,0) = 0) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ LocalContraction (fun z : E × Pair => ‖f (y+z.1,z.2)‖) := by
  have he : AnalyticAt ℝ (fun x => energy (f x)) (a,0) := (analytic_energy _).comp hf
  have hn := e.near ha hd he (fun _ => sq_nonneg _) (hz.mono fun _ h => by simp [energy,h])
  have hu : ∀ᶠ y in 𝓝 a, AnalyticAt ℝ f (y,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf.eventually_analyticAt
  apply (hn.and_eventually (hu.and hz)).mono
  rintro y ⟨⟨hy,hc⟩,ha',hz'⟩
  have hl : Continuous (fun z : E × Pair => (y+z.1,z.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  refine ⟨hy,of_energy (f := fun z : E × Pair => f (y+z.1,z.2)) ?_ ?_ hc⟩
  · exact ha'.continuousAt.comp_of_eq hl.continuousAt (by simp)
  simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hz'

end UniqueCFT.Rigidity.Newton
end
