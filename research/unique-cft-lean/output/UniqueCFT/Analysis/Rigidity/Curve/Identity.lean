module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Diagonal jets alone determine an analytic germ. The argument
compares both convergent series on the same open ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Set Filter Metric
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f g : E → F} {x : E}

theorem diagonal_germ (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (h : ∀ (n : ℕ) (v : E),
      iteratedFDeriv 𝕜 n f x (fun _ => v) = iteratedFDeriv 𝕜 n g x (fun _ => v)) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨q,s,hq⟩ := hg
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) :=
    (continuous_id'.sub continuous_const).tendsto' _ _ (sub_self x)
  have hr : ∀ᶠ y in 𝓝 (0:E), y ∈ eball 0 r := eball_mem_nhds _ hp.r_pos
  have hs : ∀ᶠ y in 𝓝 (0:E), y ∈ eball 0 s := eball_mem_nhds _ hq.r_pos
  filter_upwards [ht.eventually hr,ht.eventually hs] with y hy hy'
  have he := hp.hasSum_iteratedFDeriv hy
  simp only [h] at he
  simpa only [add_sub_cancel] using he.unique (hq.hasSum_iteratedFDeriv hy')

theorem jet_germ (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (h : ∀ n : ℕ, iteratedFDeriv 𝕜 n f x = iteratedFDeriv 𝕜 n g x) :
    f =ᶠ[𝓝 x] g :=
  diagonal_germ hf hg fun n v => DFunLike.congr_fun (h n) (fun _ => v)

theorem zero_germ (hf : AnalyticAt 𝕜 f x)
    (h : ∀ n : ℕ, iteratedFDeriv 𝕜 n f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 :=
  jet_germ hf (g := fun _ => 0) analyticAt_const (fun n => by
    rw [h n,iteratedFDeriv_fun_zero]; rfl)

end UniqueCFT.Rigidity.Curve
end
