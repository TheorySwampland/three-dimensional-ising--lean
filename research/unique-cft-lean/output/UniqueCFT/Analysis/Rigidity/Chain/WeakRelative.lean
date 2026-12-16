module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakEuclidean
public import UniqueCFT.Analysis.Rigidity.Chain.TariffLocal

/-! The local weak primitive for a general normed center space,
including every nearby zero after translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Chain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

theorem Chain.Tariff.weak_principle : WeakPrinciple E := by
  apply WeakPrinciple.from_euclidean
  intro u H hu hz hh hs
  obtain ⟨A,hA⟩ := hs
  exact Tariff.local_weak hu hz hh hA

theorem Chain.Tariff.normed_weak (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hg : ContDiffAt ℝ 1 G 0)
    (hs : ∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖) :
    WeakLocal f (paired G f) :=
  Tariff.weak_principle hf hz hg hs

theorem Relative.local_weak (h : Relative G f) (hf : AnalyticAt ℝ f 0) :
    WeakLocal f (paired G f) :=
  Tariff.normed_weak hf h.vanishes h.field h.skew

theorem Relative.translated_weak (h : Relative G f) (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ y in 𝓝 (0:E), f y = 0 →
      WeakLocal (fun x => f (y+x)) (fun x => paired G f (y+x)) :=
  WeakPrinciple.translated Tariff.weak_principle hf h.field h.skew

end UniqueCFT.Rigidity
end
