module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakGain
public import UniqueCFT.Analysis.Rigidity.Chain.WeakLocal
public import UniqueCFT.Analysis.Rigidity.Chain.WeakAlong
public import UniqueCFT.Analysis.Rigidity.Chain.Norm
public import UniqueCFT.Analysis.Rigidity.NearCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arbitrarily accurate local primitives give a center with
specified gain and loss constants. The short passage to a zero is
derived from analyticity of the actual finite-dimensional residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {H : E → ℝ} {f : E → E} {ω : Form E} {C κ K D α : ℝ}

theorem WeakPrimitive.mono {v : E → ℝ} (h : WeakPrimitive S v ω H C) (hs : T ⊆ S) :
    WeakPrimitive T v ω H C := by
  refine ⟨h.nonneg,fun x hx => h.vanishes _ (hs hx),?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h.close ε hε
  exact ⟨δ,hδ,fun x hx y hy => hh x (hs hx) y (hs hy)⟩

theorem WeakPrimitive.center_one (h : WeakPrimitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hsmall : SmallPair f ω (κ/24))
    (hκ : 0 < κ) (hC : C ≤ κ/192) (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x))
    (hf : Tendsto f (𝓝 (0:E)) (𝓝 0)) (hα : α ∈ Ioc (0:ℝ) 1)
    (hh : ∀ᶠ x in 𝓝 (0:E), |H x| ≤ D*‖f x‖^(1+α)) :
    ∃ R : Center f, R.a = κ/2 ∧ R.b = 1 ∧ R.L = κ/4+K^2/κ := by
  have ha := hα.1
  have ht : Tendsto (fun x => D*‖f x‖^(α/2)) (𝓝 (0:E)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => D*t^(α/2)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (half_pos ha).le))
    have hv : Tendsto (fun x => ‖f x‖) (𝓝 (0:E)) (𝓝 0) := by
      simpa only [norm_zero] using hf.norm
    simpa only [Function.comp_def,Real.zero_rpow (half_pos ha).ne',mul_zero] using
      hc.tendsto.comp hv
  refine ⟨⟨H,(1+α/2)⁻¹,κ/2,1,κ/4+K^2/κ,?_,?_,by positivity,one_pos,by positivity,
    ?_,h.gain_of_small hs hsmall hκ hC hb hp⟩,rfl,rfl,rfl⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hα.2])
  · rw [inv_lt_one₀ (by positivity)]
    linarith only [ha]
  filter_upwards [hh,ht.eventually_le_const zero_lt_one] with x hx he
  have hl : |H x| ≤ ‖f x‖^(1+α/2) := by
    apply hx.trans
    rw [show 1+α = α/2+(1+α/2) by ring,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity),← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) he
  rw [one_mul]
  exact (Real.rpow_le_rpow (abs_nonneg _) hl (by positivity)).trans_eq
    (Real.rpow_rpow_inv (norm_nonneg _) (by positivity))

theorem Chain.WeakLocal.center_one [FiniteDimensional ℝ E] (h : WeakLocal f ω)
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hsmall : SmallPair f ω (κ/24))
    (hκ : 0 < κ) (hK : 0 ≤ K)
    (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x)) :
    ∃ R : Center f, R.a = κ/2 ∧ R.b = 1 ∧ R.L = κ/4+K^2/κ := by
  obtain ⟨S,hs,H,C,hC,hH⟩ := h (κ/192) (by positivity)
  let T := S ∩ {x | ‖ω x‖ ≤ K*‖f x‖}
  have ht : T ∈ 𝓝 (0:E) := inter_mem hs hb
  have hu := hH.mono (show T ⊆ S from inter_subset_left)
  have hw : ∀ x ∈ T, ‖ω x‖ ≤ K*‖f x‖ := fun _ h => h.2
  obtain ⟨D,hD,α,hα,hpass⟩ := Passage.of_analytic hf hz ht
  have hl : Tendsto f (𝓝 (0:E)) (𝓝 0) := by
    simpa only [hz] using hf.continuousAt.tendsto
  refine hu.center_one ht hsmall hκ hC hb hp hl hα (D := (K*D+C*(2*D+1))*D) ?_
  filter_upwards [hpass,ht] with x hx hx'
  obtain ⟨p,h₀,h₁,hm,hv⟩ := hx
  rcases (norm_nonneg (f x)).eq_or_lt with he|he
  · rw [hu.vanishes x hx' he.symm,abs_zero]
    have := hH.nonneg
    positivity
  exact hu.along hK hw hD he h₀ h₁ hm hv

end UniqueCFT.Rigidity
end
