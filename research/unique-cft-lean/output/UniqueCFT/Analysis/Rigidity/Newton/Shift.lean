module

public import UniqueCFT.Analysis.Rigidity.Newton.Pattern
public import UniqueCFT.Analysis.Rigidity.CenterParameter
import Mathlib.Tactic.Linarith

/-! Undo the analytic translation used to center a root. Angular
differences from all the moving targets are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter Hadamard
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {b c : Track E} {δ L U : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem Branch.translate (hc : Branch c a) (hb : AnalyticAt ℝ b (a,0)) : Branch (b+c) a := by
  obtain ⟨d,hd,ha⟩ := hc
  refine ⟨d,hd,?_⟩
  have hh : AnalyticAt ℝ (fun z : E × ℝ => b (z.1,z.2^d)) (a,0) := by
    apply hb.comp_of_eq (f := fun z : E × ℝ => (z.1,z.2^d))
      (analyticAt_fst.prod (analyticAt_snd.pow d))
    rw [zero_pow hd.ne']
  exact hh.add ha

private theorem shifted_interval (hb : AnalyticAt ℝ b (a,0))
    (hl : b (a,0)-δ < L) (hu : U < b (a,0)+δ) :
    ∃ t > (0:ℝ), ∀ y ∈ ball a t, ∀ r ∈ Ioc (0:ℝ) t, ∀ u ∈ Icc L U,
      u-b (y,r) ∈ Icc (-δ) δ := by
  have hs := hb.continuousAt.eventually (Ioo_mem_nhds
    (show U-δ < b (a,0) by linarith only [hu]) (show b (a,0) < L+δ by linarith only [hl]))
  obtain ⟨t,ht,hh⟩ := Metric.eventually_nhds_iff_ball.mp hs
  refine ⟨t/2,half_pos ht,?_⟩
  intro y hy r hr u h
  have hm : (y,r) ∈ ball (a,(0:ℝ)) t := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact ⟨(mem_ball.mp hy).trans (half_lt_self ht),hr.2.trans_lt (half_lt_self ht)⟩
  obtain ⟨h₁,h₂⟩ := hh _ hm
  exact ⟨by linarith only [h₂,h.1],by linarith only [h₁,h.2]⟩

theorem Pattern.shift (p : Pattern (shifted b f) a (-δ) δ m)
    (hb : AnalyticAt ℝ b (a,0)) (hB : ∀ c ∈ p.B, c (a,0) = 0)
    (hL : L < b (a,0)) (hU : b (a,0) < U) (hl : b (a,0)-δ < L)
    (hu : U < b (a,0)+δ) : Nonempty (Pattern f a L U m) := by
  obtain ⟨C,hC,d,hd,he⟩ := p.estimates
  obtain ⟨t,ht,hh⟩ := shifted_interval hb hl hu
  let B := p.B.image (fun c => b+c)
  refine ⟨⟨B,?_,?_,C,hC,min d t,lt_min hd ht,?_⟩⟩
  · intro g hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hg
    exact (p.branch c hc).translate hb
  · intro g hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hg
    rw [Pi.add_apply,hB c hc,add_zero]
    exact ⟨hL,hU⟩
  intro y hy r hr u hu'
  have hr' := le_min_iff.mp hr.2
  have h₁ := hh y (ball_subset_ball (min_le_right _ _) hy) r ⟨hr.1,hr'.2⟩ u hu'
  obtain ⟨⟨c,hc,hc'⟩,h⟩ :=
    he y (ball_subset_ball (min_le_left _ _) hy) r ⟨hr.1,hr'.1⟩ _ h₁
  constructor
  · refine ⟨b+c,Finset.mem_image_of_mem _ hc,?_⟩
    rw [Pi.add_apply,← sub_sub]
    simpa only [shifted,add_sub_cancel] using hc'
  intro z hz s hs w hw K hK hf
  have h₂ := hh z (ball_subset_ball (min_le_right _ _) hz) s ⟨hs.1,hs.2.trans hr'.2⟩ w hw
  have h₃ : Follows p.B K y r (u-b (y,r)) z s (w-b (z,s)) := by
    intro j hj
    have hu := hf (b+j) (Finset.mem_image_of_mem _ hj)
    simpa only [Pi.add_apply,← sub_sub] using hu
  simpa only [shifted,add_sub_cancel] using h z (ball_subset_ball (min_le_left _ _) hz)
    s hs _ h₂ K hK h₃

end UniqueCFT.Rigidity.Newton
end
