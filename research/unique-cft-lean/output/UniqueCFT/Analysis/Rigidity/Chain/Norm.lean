module

public import UniqueCFT.Analysis.Rigidity.Chain.Passage
public import UniqueCFT.Analysis.Rigidity.Chain.Compare
public import UniqueCFT.Analysis.Rigidity.Gradient.Descent
public import UniqueCFT.Analysis.Rigidity.Chain.Local
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Positivity

/-! Use a squared Euclidean norm to obtain descent for an analytic
vector residual, then return to its given norm. This leaves only
the chain filling as a geometric input near an analytic zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Metric Filter
open scoped Topology Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {S : Set E}

theorem Passage.of_analytic (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hs : S ∈ 𝓝 (0:E)) :
    ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, Passage S (fun x => ‖f x‖) D α := by
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let L : F ≃L[ℝ] Y := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  let g := fun x => L (f x)
  let v := fun x => ‖g x‖
  have hg : AnalyticAt ℝ g 0 := ((L : F →L[ℝ] Y).analyticAt _).comp hf
  have ha : AnalyticAt ℝ (fun x => (v x)^2) 0 := by
    have he : (fun x => (v x)^2) = fun x => B (g x) (g x) :=
      funext fun x => (real_inner_self_eq_norm_sq (g x)).symm
    rw [he]
    exact (B.analyticAt_bilinear _).comp (hg.prod hg)
  have hv : ∀ x, 0 ≤ v x := fun _ => norm_nonneg _
  have hv₀ : v 0 = 0 := by simp [v,g,hz]
  have hc : ∀ᶠ x in 𝓝 (0:E), ContinuousAt v x :=
    hg.eventually_analyticAt.mono fun _ h => h.continuousAt.norm
  obtain ⟨d⟩ := Descent.of_analytic hv hv₀ ha
  let K := max 1 (max ‖L.toContinuousLinearMap‖ ‖L.symm.toContinuousLinearMap‖)
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < max d.B 1 := zero_lt_one.trans_le (le_max_right _ _)
  have h₁ (x : E) : ‖f x‖ ≤ K * v x := by
    have h := L.symm.toContinuousLinearMap.le_of_opNorm_le
      ((le_max_right _ _).trans (le_max_right _ _ : _ ≤ K)) (g x)
    rwa [ContinuousLinearEquiv.coe_coe,show g x = L (f x) from rfl,
      ContinuousLinearEquiv.symm_apply_apply] at h
  have h₂ (x : E) : v x ≤ K * ‖f x‖ :=
    L.toContinuousLinearMap.le_of_opNorm_le
      ((le_max_left _ _).trans (le_max_right _ _ : _ ≤ K)) _
  exact ⟨_,lt_of_lt_of_le (by positivity : 0 < K * max d.B 1 * K) (le_max_left _ _),
    d.α,⟨d.pos,d.le_one⟩,(d.passage hv hv₀ hc hs).compare hd d.pos hv
      (fun _ => norm_nonneg _) hk h₁ h₂⟩

theorem Chain.Local.of_analytic (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hfill : ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧
      ∃ C ≥ (0:ℝ), Fills S (fun x => ‖f x‖) C) :
    Local (fun x => ‖f x‖) := by
  intro r hr
  obtain ⟨S,hs,hS,h⟩ := hfill r hr
  exact ⟨S,hs,hS,h,Passage.of_analytic hf hz hs⟩

end UniqueCFT.Rigidity
end
