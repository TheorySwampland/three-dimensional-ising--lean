module

public import UniqueCFT.Analysis.Rigidity.Gradient.Descent
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common gradient exponent for the small positive levels of
an analytic function on a compact set. The level cutoffs and
exponents are chosen simultaneously, including near the boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem gradient (K : Set E) (hK : IsCompact K) (ψ : E → ℝ) (ha : AnalyticOnNhd ℝ ψ K) :
    ∃ δ c θ : ℝ, 0 < δ ∧ 0 < c ∧ θ < 1 ∧
      ∀ x ∈ K, ψ x ∈ Ioc 0 δ → c * (ψ x)^θ ≤ ‖fderiv ℝ ψ x‖ := by
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  have he (n) : 0 < e n := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra! bad
  choose x hx hψ hfail using fun n =>
    bad (e n) (e n) (1-e n) (he n) (he n) (sub_lt_self _ (he n))
  obtain ⟨y,hy,k,hk,hlim⟩ := hK.tendsto_subseq hx
  have hlim' : Tendsto (ψ ∘ x) atTop (𝓝 0) := squeeze_zero
    (fun n => (hψ n).1.le) (fun n => (hψ n).2) ht
  have hz : ψ y = 0 := tendsto_nhds_unique ((ha y hy).continuousAt.tendsto.comp hlim)
    (hlim'.comp hk.tendsto_atTop)
  have ha' : AnalyticAt ℝ (fun z => ψ (z+y)) 0 :=
    (show AnalyticAt ℝ ψ (0+y) by simpa using ha y hy).comp (f := fun z => z+y)
      (analyticAt_id.add analyticAt_const)
  obtain ⟨c,θ,hc,_,hθ,hg⟩ := gradient_analytic ha' (by simpa using hz)
  have hd : Tendsto (fun n => x (k n)-y) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using hlim.sub_const y
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((hd.eventually hg).and
    ((hlim.eventually (ha y hy).eventually_analyticAt).and
      (((ht.comp hk.tendsto_atTop).eventually (gt_mem_nhds hc)).and
        ((ht.comp hk.tendsto_atTop).eventually (gt_mem_nhds (sub_pos.mpr hθ)))))).exists
  change e (k n) < c at h₃
  change e (k n) < 1 - θ at h₄
  change AnalyticAt ℝ ψ (x (k n)) at h₂
  have hdx : HasFDerivAt (fun z => z+y) (1 : E →L[ℝ] E) (x (k n)-y) :=
    (hasFDerivAt_id _).add_const y
  have heq : fderiv ℝ (fun z => ψ (z+y)) (x (k n)-y) = fderiv ℝ ψ (x (k n)) := by
    have hfd : HasFDerivAt ψ (fderiv ℝ ψ (x (k n))) ((x (k n)-y)+y) := by
      rw [sub_add_cancel]
      exact h₂.differentiableAt.hasFDerivAt
    exact (hfd.comp (x (k n)-y) (f := fun z => z+y) hdx).fderiv
  rw [heq,sub_add_cancel] at h₁
  have hp := (hψ (k n)).1
  have hle : ψ (x (k n)) ≤ 1 := (hψ (k n)).2.trans (by
    unfold e
    exact (div_le_one (by positivity)).mpr (by simp))
  apply (hfail (k n)).not_ge
  exact (mul_le_mul h₃.le (Real.rpow_le_rpow_of_exponent_ge hp hle (by linarith only [h₄]))
    (Real.rpow_nonneg hp.le _) hc.le).trans (h₁ hp)

end UniqueCFT.Rigidity.Velocity.LogBound
end
