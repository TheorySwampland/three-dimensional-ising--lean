module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogAngles
public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
import Mathlib.Tactic.Linarith

/-! Every nonzero chord in the configuration uses the same decreasing
speed as a function of log radius. Chords of length zero vanish by the
original linkage condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε : ℝ} {p V : ι → E}

theorem LogRates.blend (h : LogRates ε p V) (hv : Linked F C ε p V)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) :
    ∃ u : ℝ → ℝ, Blend u C ε ∧
      ∀ i j, ‖(V j - V i) - Blend.ray u (p j - p i)‖ ≤ 2*ε*‖p j-p i‖ := by
  let A := {a : ι × ι // 0 < ‖chord p a‖}
  let r (a : A) := Real.log ‖chord p a.val‖
  let l (a : A) := rate (chord p a.val) (chord V a.val)
  let K (a : A) : Set ℝ := {l a}
  have hk (a : A) : (K a).Nonempty ∧ IsCompact (K a) ∧ Convex ℝ (K a) ∧ K a ⊆ Icc (1:ℝ) C :=
    ⟨singleton_nonempty _,isCompact_singleton,convex_singleton _,singleton_subset_iff.mpr
      (hv.bounds a.val)⟩
  obtain ⟨u,hu,hb⟩ := Blend.select hC hε hε r K hk
    (fun a b => ⟨l a,rfl,l b,rfl,h a.val b.val a.property b.property⟩)
  refine ⟨u,hu,fun i j => ?_⟩
  let s := (i,j)
  change ‖chord V s - u (Real.log ‖chord p s‖) • chord p s‖ ≤ 2*ε*‖chord p s‖
  rcases (norm_nonneg (chord p s)).eq_or_lt with h₀|ht
  · have he := norm_eq_zero.mp h₀.symm
    simpa only [he,smul_zero,sub_zero,norm_zero,mul_zero] using hv.error s
  obtain ⟨b,hb',he⟩ := hb ⟨s,ht⟩
  change b = rate (chord p s) (chord V s) at hb'
  rw [hb'] at he
  change |u (Real.log ‖chord p s‖) - _| ≤ ε at he
  let a := rate (chord p s) (chord V s)
  let d := u (Real.log ‖chord p s‖)
  have hd : ‖a • chord p s - d • chord p s‖ ≤ ε*‖chord p s‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a • chord p s) _).trans ?_
  linarith only [hd,show ‖chord V s - a • chord p s‖ ≤ ε*‖chord p s‖ from hv.error s]

theorem blended_ball [FiniteDimensional ℝ E] [Fintype ι]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ (V : ι → E) (u : ℝ → ℝ), Linked F C ε p V ∧ Blend u C ε ∧
        ∀ i j, ‖(V j - V i) - Blend.ray u (p j - p i)‖ ≤ 2*ε*‖p j-p i‖ := by
  obtain ⟨C,hC,r,hr,h⟩ := log_ball (ι := ι) hF hz hn hε
  refine ⟨C,hC,r,hr,fun p hp => ?_⟩
  obtain ⟨V,hv,hl⟩ := h p hp
  obtain ⟨u,hu,he⟩ := hl.blend hv hC hε.le
  exact ⟨V,u,hv,hu,he⟩

end UniqueCFT.Rigidity.Velocity
end
