module

public import UniqueCFT.Analysis.Rigidity.Chain.Continuous
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact

/-! A continuous modulus with at most square-root growth. After
smoothing the original modulus, take the maximum of capped square-root
profiles over the compact interval of relevant chord lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {σ : ℝ → ℝ} {B : ℝ}

private theorem cap_scale {b : ℝ} (hb : 1 ≤ b) (t u : ℝ) :
    min 1 (Real.sqrt (b*t/u)) ≤ Real.sqrt b * min 1 (Real.sqrt (t/u)) := by
  rw [mul_div_assoc,Real.sqrt_mul (zero_le_one.trans hb)]
  rcases le_total 1 (Real.sqrt (t/u)) with h|h
  · rw [min_eq_left h,mul_one]
    exact (min_le_left _ _).trans (Real.one_le_sqrt.mpr hb)
  rw [min_eq_right h]
  exact min_le_right _ _

theorem Modulus.root_majorant (h : Modulus σ) (hB : 0 < B) :
    ∃ τ : ℝ → ℝ, Modulus τ ∧ Continuous τ ∧ (∀ t ≤ B, σ t ≤ τ t) ∧
      ∀ b : ℝ, 1 ≤ b → ∀ t : ℝ, τ (b*t) ≤ Real.sqrt b * τ t := by
  obtain ⟨η,hm,hc,he⟩ := h.majorant
  have hη : η 0 = 0 := tendsto_nhds_unique (hc.tendsto 0) hm.tendsto
  let K := fun t u => η u * min 1 (Real.sqrt (t/u))
  let τ := fun t => sSup (K t '' Icc 0 B)
  have hn (t u) : 0 ≤ K t u :=
    mul_nonneg (hm.nonneg _) (le_min zero_le_one (Real.sqrt_nonneg _))
  have hk : Continuous (Function.uncurry K) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.2 = 0
    · have h₀ : Function.uncurry K z = 0 := by simp [Function.uncurry,K,hz,hη]
      have ht : Tendsto (fun x : ℝ × ℝ => η x.2) (𝓝 z) (𝓝 0) :=
        (hc.comp continuous_snd).tendsto' z 0 (by rw [Function.comp_apply,hz,hη])
      rw [ContinuousAt,h₀]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun x => hn x.1 x.2)
        (fun x => mul_le_of_le_one_right (hm.nonneg x.2) (min_le_left _ _))
    exact (hc.comp continuous_snd).continuousAt.mul
      (continuousAt_const.min (continuousAt_fst.div continuousAt_snd hz).sqrt)
  have hc' : Continuous τ := isCompact_Icc.continuous_sSup (f := K) hk
  have hu (t : ℝ) : ∃ u ∈ Icc 0 B, τ t = K t u ∧ ∀ v ∈ Icc 0 B, K t v ≤ K t u :=
    isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr hB.le)
      (show Continuous (K t) from hk.comp <| .prodMk_right t).continuousOn
  have hx (t u) (h : u ∈ Icc 0 B) : K t u ≤ τ t := by
    obtain ⟨v,_,hv,ha⟩ := hu t
    exact (ha u h).trans_eq hv.symm
  have h₀ : τ 0 = 0 := by
    obtain ⟨u,_,h',_⟩ := hu 0
    simp [h',K]
  have hp (t) : 0 ≤ τ t := (hn t 0).trans (hx t 0 (left_mem_Icc.mpr hB.le))
  refine ⟨τ,⟨hp,?_,hc'.tendsto' _ _ h₀⟩,hc',?_,?_⟩
  · intro s t hst
    obtain ⟨u,hu',hs,_⟩ := hu s
    rw [hs]
    exact (mul_le_mul_of_nonneg_left
      (min_le_min (le_refl (1:ℝ)) (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hst hu'.1)))
      (hm.nonneg u)).trans (hx t u hu')
  · intro t ht
    rcases le_or_gt t 0 with ht'|ht'
    · exact (he t).trans ((hm.mono ht').trans (hη.trans_le (hp t)))
    refine (he t).trans (le_trans ?_ (hx t t ⟨ht'.le,ht⟩))
    simp [K,div_self ht'.ne']
  intro b hb t
  obtain ⟨u,hu',hs,_⟩ := hu (b*t)
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (cap_scale hb t u) (hm.nonneg u)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hx t u hu') (Real.sqrt_nonneg _)

end UniqueCFT.Rigidity.Chain
end
