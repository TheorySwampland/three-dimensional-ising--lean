module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffCut
public import UniqueCFT.Analysis.Rigidity.Chain.TariffImprove
public import UniqueCFT.Analysis.Rigidity.Chain.TariffPrimitive
public import UniqueCFT.Analysis.Rigidity.Chain.TariffShort

/-! A shortest profitable path would have positive residuals at
every vertex. The first variation then improves its maximum, so
the free-end tariff supplies the primitive at the chosen price. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β ε K : ℝ}

theorem bound (hβ : β ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hK : 1 ≤ K) :
    ∃ r > (0:ℝ), ∀ {S : Set E} {v : E → ℝ} {ω : Form E} {U : E → E} {B : ℝ},
      IsCompact S → 0 ∈ S → (∀ x ∈ S, 0 ≤ v x) → v 0 = 0 →
      ContinuousOn v S → ContinuousOn ω S → (∀ x ∈ S, ‖ω x‖ ≤ K*v x) →
      (∀ x ∈ S, ∀ y ∈ S, |v x-v y| ≤ K*‖y-x‖) → (∀ x ∈ S, v x ≤ r) →
      Decrease S β ε v ω U B → ∃ H : E → ℝ, WeakPrimitive S v ω H ε := by
  obtain ⟨r,hr,hshort⟩ := short_of_fee (E := E) hβ hε hK
  refine ⟨r,hr,?_⟩
  intro S v ω U B hS h₀ hn hz hv hω hw hl hs hd
  refine primitive hS hv hn h₀ hz hβ.1 hε.le ?_
  intro m u hu
  by_contra! hbad
  obtain ⟨n,p,hpos,hp,_,hmax,hfee⟩ := tight hS hv hω hβ.1 hn hu hbad
  have hm (i) (hi : i ≤ n) : v (p i) ∈ Icc (0:ℝ) r :=
    ⟨hn _ (hp _ hi),hs _ (hp _ hi)⟩
  have ht (i) (hi : i < n) : short v 1 (p i) (p (i+1)) :=
    hshort (hm i hi.le) (hm _ hi) (hw _ (hp _ hi.le)) (hw _ (hp _ hi))
      (hl _ (hp _ hi.le) _ (hp _ hi)) (hfee i hi)
  obtain ⟨q,hq,hgain⟩ := hd.improve hpos hp ht
  exact hgain.not_ge (hmax q hq)

end UniqueCFT.Rigidity.Chain.Tariff
end
