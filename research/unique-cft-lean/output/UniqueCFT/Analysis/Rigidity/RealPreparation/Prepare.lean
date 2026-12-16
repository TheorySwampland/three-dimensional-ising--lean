module

public import UniqueCFT.Analysis.Rigidity.RealPreparation.Coordinate
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-! Real Weierstrass preparation in any finite-dimensional normed
parameter space, with a scalar distinguished variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Type} {f : E × ℝ → ℝ}

def encode (b : E ≃L[ℝ] (σ → ℝ)) (z : E × ℝ) (i : Option σ) : ℝ :=
  i.elim z.2 (b z.1)

def decode (b : E ≃L[ℝ] (σ → ℝ)) (x : Option σ → ℝ) : E × ℝ :=
  (b.symm (x ∘ some),x none)

theorem decode_encode (b : E ≃L[ℝ] (σ → ℝ)) (z : E × ℝ) :
    decode b (encode b z) = z := by
  change (b.symm (b z.1),z.2) = z
  rw [b.symm_apply_apply]

theorem encode_zero (b : E ≃L[ℝ] (σ → ℝ)) : encode b (0,0) = 0 := by
  funext i
  cases i <;> simp [encode]

theorem decode_zero (b : E ≃L[ℝ] (σ → ℝ)) (t : ℝ) : decode b (axisLine σ t) = (0,t) := by
  change (b.symm 0,t) = (0,t)
  rw [map_zero]

variable [Fintype σ]

theorem encode_analytic (b : E ≃L[ℝ] (σ → ℝ)) : AnalyticAt ℝ (encode b) (0,0) := by
  apply AnalyticAt.pi (f := fun i z => encode b z i)
  rintro (_|i)
  · exact analyticAt_snd
  let p : (σ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hb : AnalyticAt ℝ (fun z : E × ℝ => b z.1) (0,0) :=
    ((b : E →L[ℝ] σ → ℝ).analyticAt 0).comp (f := Prod.fst) analyticAt_fst
  exact (p.analyticAt _).comp hb

theorem decode_analytic (b : E ≃L[ℝ] (σ → ℝ)) : AnalyticAt ℝ (decode b) 0 := by
  let L : (Option σ → ℝ) →L[ℝ] (σ → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (some i)
  let p : (Option σ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj none
  exact (((b.symm : (σ → ℝ) →L[ℝ] E).analyticAt _).comp (L.analyticAt _)).prod
    (p.analyticAt _)

theorem prepare_with (b : E ≃L[ℝ] (σ → ℝ)) (hf : AnalyticAt ℝ f (0,0))
    (hne : ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0) :
    ∃ n : ℕ, ∃ c : Fin n → E → ℝ, ∃ u : E × ℝ → ℝ,
      (∀ j, AnalyticAt ℝ (c j) 0) ∧ (∀ j, c j 0 = 0) ∧
      AnalyticAt ℝ u (0,0) ∧ u (0,0) ≠ 0 ∧ ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)),
        f z = u z * (z.2 ^ n + ∑ j : Fin n, c j z.1 * z.2 ^ j.val) := by
  have hg : AnalyticAt ℝ (f ∘ decode b) 0 := hf.comp_of_eq (decode_analytic b)
    (by rw [← encode_zero b,decode_encode])
  have hn : ¬∀ᶠ t in 𝓝 (0:ℝ), (f ∘ decode b) (axisLine σ t) = 0 := by
    simpa only [Function.comp_apply,decode_zero] using hne
  obtain ⟨n,c,u,hc,hc₀,hu,hu₀,he⟩ := coordinate hg hn
  have ha := encode_analytic b
  refine ⟨n,fun j => c j ∘ b,u ∘ encode b,?_,?_,hu.comp_of_eq ha (encode_zero b),
    by rwa [Function.comp_apply,encode_zero],?_⟩
  · exact fun j => (hc j).comp_of_eq ((b : E →L[ℝ] σ → ℝ).analyticAt 0) (map_zero _)
  · exact fun j => by simp only [Function.comp_apply,map_zero,hc₀]
  have ht : Tendsto (encode b) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [encode_zero] using ha.continuousAt.tendsto
  filter_upwards [ht.eventually he] with z hz
  rw [Function.comp_apply,decode_encode] at hz
  exact hz

theorem prepare [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f (0,0))
    (hne : ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0) :
    ∃ n : ℕ, ∃ c : Fin n → E → ℝ, ∃ u : E × ℝ → ℝ,
      (∀ j, AnalyticAt ℝ (c j) 0) ∧ (∀ j, c j 0 = 0) ∧
      AnalyticAt ℝ u (0,0) ∧ u (0,0) ≠ 0 ∧ ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)),
        f z = u z * (z.2 ^ n + ∑ j : Fin n, c j z.1 * z.2 ^ j.val) :=
  prepare_with (Module.finBasis ℝ E).equivFunL hf hne

end UniqueCFT.Rigidity.RealPreparation
end
