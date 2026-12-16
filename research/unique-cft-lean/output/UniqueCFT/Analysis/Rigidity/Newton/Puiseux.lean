module

public import UniqueCFT.Analysis.Rigidity.Newton.Resolved
import Mathlib.Tactic.Positivity

/-! A single real ramification covers all real zeros in a compact
angular interval, with no parameter dependence. Constant endpoint
branches are retained to sample the intervening open intervals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology Classical

variable {L U : ℝ} {f : ℝ × ℝ → ℝ}

theorem puiseux (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f (0,u))
    (hl : f (0,L) ≠ 0) (hu : f (0,U) ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : Finset (ℝ → ℝ), (fun _ => L) ∈ B ∧ (fun _ => U) ∈ B ∧
      (∀ b ∈ B, AnalyticAt ℝ b 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ Icc L U, f (t^d,u) = 0 → ∃ b ∈ B, b t = u := by
  let g (z : (ℝ × ℝ) × ℝ) := f (z.1.2,z.2)
  have hg (u : ℝ) (h : u ∈ Icc L U) : AnalyticAt ℝ g ((0,0),u) :=
    (hf u h).comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.2,z.2)) (x := ((0,0),u))
      ((analyticAt_snd.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)
  have hd : ∀ᶠ y in 𝓝 (0:ℝ), y ∈ univ → Detects univ y :=
    Eventually.of_forall fun _ _ _ _ h => h.mono fun _ h => h (mem_univ _)
  obtain ⟨a,_,⟨P⟩⟩ := (resolved (mem_univ 0) hd hLU hg hl hu).exists
  obtain ⟨d,hd',ha⟩ := common_power P.B P.branch
  let lift (b : Track ℝ) (t : ℝ) := b (a,t^d)
  refine ⟨d,hd',P.B.image lift,Finset.mem_image.mpr ⟨_,P.left,rfl⟩,
    Finset.mem_image.mpr ⟨_,P.right,rfl⟩,?_,?_⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact (ha c hc).comp (f := fun t => (a,t)) (x := 0) (analyticAt_const.prod analyticAt_id)
  obtain ⟨D,_,α,hα,δ,hδ,hs⟩ := P.short
  have ht : Tendsto (fun t : ℝ => t^d) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t^d) := continuous_id'.pow d
    exact (h.tendsto' 0 0 (zero_pow hd'.ne')).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually_le_const hδ,self_mem_nhdsWithin] with t ht hp u h hzero
  have hpos := pow_pos (show 0 < t from hp) d
  have hh := hs a (mem_ball_self hδ) (t^d) ⟨hpos,ht⟩ u h
  have he : g ((a,t^d),u) = 0 := hzero
  rw [he,abs_zero,Real.zero_rpow hα.1.ne',mul_zero] at hh
  obtain ⟨b,hb,_,hgap,_⟩ := hh.resolve_left hpos.not_ge
  exact ⟨lift b,Finset.mem_image_of_mem _ hb,(sub_eq_zero.mp (abs_nonpos_iff.mp hgap)).symm⟩

end UniqueCFT.Rigidity.Newton
end
