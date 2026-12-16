module

public import UniqueCFT.Analysis.Rigidity.Gradient.Descent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform gradient inequality near a compact family of zeros. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

private theorem gradient_center {g : E → ℝ} {a : E} (hg : AnalyticAt ℝ g a)
    (hz : g a = 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 a,
      g z ≤ 1 ∧ (0 < g z → g z ^ t ≤ C * ‖fderiv ℝ g z‖) := by
  have ha : AnalyticAt ℝ (fun x => g (x+a)) 0 :=
    hg.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)
  obtain ⟨c,t,hc,ht,ht',h⟩ := gradient_analytic ha (by simpa using hz)
  have hu : Tendsto (fun z => z-a) (𝓝 a) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)
  refine ⟨t,⟨by linarith only [ht],ht'⟩,c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [hu.eventually h,hg.continuousAt.eventually_le_const
    (show g a < 1 by rw [hz]; exact zero_lt_one)] with z hv hw
  refine ⟨hw,fun hp => ?_⟩
  rw [fderiv_comp_add_right,sub_add_cancel] at hv
  exact (le_inv_mul_iff₀ hc).mpr (hv hp)

theorem uniform_gradient {g : E × B → ℝ} {K : Set B} (hK : IsCompact K)
    (hg : ∀ a ∈ K, AnalyticAt ℝ g (0,a)) (hz : ∀ a ∈ K, g (0,a) = 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ∀ a ∈ K,
      0 < g (x,a) → g (x,a)^t ≤ C * ‖fderiv ℝ g (x,a)‖ := by
  let P := fun (t C : ℝ) (z : E × B) =>
    g z ≤ 1 ∧ (0 < g z → g z ^ t ≤ C * ‖fderiv ℝ g z‖)
  have hm {t C s D : ℝ} {z} (ht : t ≤ s) (hc : C ≤ D) (h : P t C z) : P s D z :=
    ⟨h.1,fun hp => (Real.rpow_le_rpow_of_exponent_ge hp h.1 ht).trans
      ((h.2 hp).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))⟩
  suffices ∃ t ∈ Ioo (0:ℝ) 1, ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ∀ a ∈ K, P t C (x,a) by
    obtain ⟨t,ht,C,hC,h⟩ := this
    exact ⟨t,ht,C,hC,h.mono (fun _ hx a ha => (hx a ha).2)⟩
  apply hK.induction_on (p := fun U => ∃ t ∈ Ioo (0:ℝ) 1, ∃ C > (0:ℝ),
    ∀ᶠ x in 𝓝 (0:E), ∀ a ∈ U, P t C (x,a))
  · exact ⟨1/2,by constructor <;> norm_num,1,zero_lt_one,by simp⟩
  · rintro U V h ⟨t,ht,C,hC,h₁⟩
    exact ⟨t,ht,C,hC,h₁.mono (fun _ hx a ha => hx a (h ha))⟩
  · rintro U V ⟨t,ht,C,hC,h₁⟩ ⟨s,hs,D,_,h₂⟩
    refine ⟨max t s,⟨lt_max_of_lt_left ht.1,max_lt ht.2 hs.2⟩,
      max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [h₁,h₂] with x hx hy a ha
    rcases ha with ha|ha
    · exact hm (le_max_left _ _) (le_max_left _ _) (hx a ha)
    exact hm (le_max_right _ _) (le_max_right _ _) (hy a ha)
  intro a ha
  obtain ⟨t,ht,C,hC,h⟩ := gradient_center (hg a ha) (hz a ha)
  change ∀ᶠ z in 𝓝 ((0:E),a), P t C z at h
  rw [nhds_prod_eq] at h
  obtain ⟨U,hu,hh⟩ := Filter.mem_prod_iff_right.mp h
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,t,ht,C,hC,hh⟩

end UniqueCFT.Rigidity.Chain
end
