module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogClosed
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FunProp

/-! Include one extra scalar and add it to all probes. In the limit
the extra scalar has zero velocity. This forces every zero probe to
have zero velocity, even when some other probes are nonzero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def Tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type*) : Prop :=
  ∀ f : ι → E → ℝ, (∀ i, AnalyticAt ℝ (f i) 0) →
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:E), (∀ i, f i x ≠ 0) →
      ∃ v : E, ∀ i, |fderiv ℝ (f i) x v / f i x - Real.log (f i x)| ≤ C

def CompleteTangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type*) : Prop :=
  ∀ f : ι → E → ℝ, (∀ i, AnalyticAt ℝ (f i) 0) →
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:E), ∃ v : E,
      ∀ i, |fderiv ℝ (f i) x v - f i x * Real.log (f i x)| ≤ C * |f i x|

private def lift (f : ι → E → ℝ) : Option ι → E × ℝ → ℝ
  | none => Prod.snd
  | some i => fun z => f i z.1 + z.2

theorem complete_of_tangent (ht : Tangent (E × ℝ) (Option ι)) :
    CompleteTangent E ι := by
  intro f hf
  obtain ⟨C,hC,h⟩ := ht (lift f) (by
    rintro (_|i)
    · exact analyticAt_snd
    exact ((hf i).comp (x := (0:E × ℝ)) analyticAt_fst).add analyticAt_snd)
  have h₀ : ∀ᶠ x in 𝓝 (0:E), ∀ i, AnalyticAt ℝ (f i) x :=
    eventually_all.mpr fun i => (hf i).eventually_analyticAt
  have h₁ : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto _
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,h₁.eventually h.eventually_nhds] with x hx hh
  let s (t : ℝ) (i : Option ι) := lift f i (x,t)
  let L (i : Option ι) := fderiv ℝ (lift f i) (x,0)
  have he (i : ι) (t : ℝ) : fderiv ℝ (lift f (some i)) (x,t) =
      (fderiv ℝ (f i) x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        ContinuousLinearMap.snd ℝ E ℝ :=
    (((hx i).differentiableAt.hasFDerivAt.comp (x,t) (hasFDerivAt_fst (p := (x,t)))).add
      (hasFDerivAt_snd (p := (x,t)))).fderiv
  have hl (i : Option ι) (t : ℝ) : L i = fderiv ℝ (lift f i) (x,t) := by
    cases i with
    | none =>
      exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,(0:ℝ)))).fderiv.trans
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t))).fderiv.symm
    | some i => exact (he i 0).trans (he i t).symm
  have hs : Continuous s := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_id
    | some i =>
      change Continuous (fun t : ℝ => f i x + t)
      exact continuous_const.add continuous_id'
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, s t i ≠ 0 := by
    apply eventually_all.mpr
    rintro (_|i)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (show 0 < t from ht).ne'
    by_cases hi : f i x = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [s,lift,hi,zero_add] using (show 0 < t from ht).ne'
    have hw : ContinuousAt (fun t => s t (some i)) 0 :=
      ((continuous_apply (some i)).comp hs).continuousAt
    exact (hw.eventually_ne (show s 0 (some i) ≠ 0 by simpa [s,lift] using hi)).filter_mono
      nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝[>] 0) (𝓝 (x,0)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  obtain ⟨v,hv⟩ := close L s (zero_le_one.trans hC) hs.continuousAt (by
    filter_upwards [hn,ht.eventually hh] with t hne hu
    obtain ⟨v,hv⟩ := hu hne
    exact ⟨hne,v,fun i => by rw [hl i t]; exact hv i⟩)
  have hz : v.2 = 0 := by
    have hn := hv none
    have hL : L none = ContinuousLinearMap.snd ℝ E ℝ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,(0:ℝ)))).fderiv
    rw [hL] at hn
    change |v.2 - 0 * Real.log 0| ≤ C * |(0:ℝ)| at hn
    simpa only [zero_mul,sub_zero,abs_zero,mul_zero,abs_nonpos_iff] using hn
  refine ⟨v.1,fun i => ?_⟩
  have hh := hv (some i)
  unfold L at hh
  rw [he] at hh
  change |fderiv ℝ (f i) x v.1 + v.2 - (f i x+0) * Real.log (f i x+0)| ≤
    C * |f i x+0| at hh
  simpa only [hz,add_zero] using hh

end UniqueCFT.Rigidity.Velocity.LogBound
end
