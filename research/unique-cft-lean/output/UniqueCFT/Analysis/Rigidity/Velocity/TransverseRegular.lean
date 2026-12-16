module

public import UniqueCFT.Analysis.Rigidity.Velocity.TransverseLine
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! Uniformity under a simultaneous displacement and tilt of a
regular line. The spacing test is allowed to vary at every sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Transverse

open Set Filter Metric Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {e : E}

def trace (F : E → ℝ) (e : E) (z : (E × E) × ℝ) := F (z.1.1+z.2 • (e+z.1.2))

private theorem trace_analytic (hF : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (trace F e) (0,0) := by
  exact hF.comp_of_eq (f := fun z : (E × E) × ℝ => z.1.1+z.2 • (e+z.1.2))
    ((analyticAt_fst.comp analyticAt_fst).add (analyticAt_snd.smul (analyticAt_const.add (analyticAt_snd.comp analyticAt_fst))))
    (by simp)

private theorem trace_normal (hF : AnalyticAt ℝ F 0) (e : E) :
    ∀ᶠ z in 𝓝 ((0:E × E),(0:ℝ)), normal (trace F e) z =
      fderiv ℝ F (z.1.1+z.2 • (e+z.1.2)) (e+z.1.2) := by
  have ht : ContinuousAt (fun z : (E × E) × ℝ => z.1.1+z.2 • (e+z.1.2)) (0,0) :=
    continuousAt_fst.fst.add (continuousAt_snd.smul (continuousAt_const.add continuousAt_fst.snd))
  have he : Tendsto (fun z : (E × E) × ℝ => z.1.1+z.2 • (e+z.1.2)) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add] using ht.tendsto
  filter_upwards [(trace_analytic (e := e) hF).eventually_analyticAt,
    he.eventually hF.eventually_analyticAt] with z hz hg
  have hd : HasDerivAt (fun t : ℝ => z.1.1 + t • (e+z.1.2)) (e+z.1.2) z.2 := by
    simpa only [one_smul] using (((hasDerivAt_id' z.2).smul_const (e+z.1.2)).const_add z.1.1)
  exact (vertical hz).unique (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd)

theorem regular [FiniteDimensional ℝ E] (hF : AnalyticAt ℝ F 0) (he : ¬∀ᶠ t in 𝓝 (0:ℝ), F (t • e) = 0) :
    ∃ m : ℕ, ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∀ d ∈ ball e r,
      ∃ b : Fin m → ℝ, ∀ t ∈ ball (0:ℝ) r, ∀ a ∈ Icc (0:ℝ) r,
        (∀ i, a ≤ |t-b i|) →
        a * |fderiv ℝ F (x+t • d) d| ≤ ((m:ℝ)+1) * |F (x+t • d)| := by
  have hn : ¬∀ᶠ t in 𝓝 (0:ℝ), trace F e (0,t) = 0 := by simpa only [trace,
    Prod.fst_zero,Prod.snd_zero,add_zero,zero_add] using he
  obtain ⟨m,r,hr,h⟩ := lines (trace_analytic hF) hn
  obtain ⟨s,hs,hs'⟩ := eventually_nhds_iff_ball.mp (trace_normal hF e)
  refine ⟨m,min r s,lt_min hr hs,fun x hx d hd => ?_⟩
  have hu : (x,d-e) ∈ ball (0:E × E) (min r s) := by
    apply mem_ball.mpr
    exact max_lt (mem_ball.mp hx) (by simpa only [Prod.snd_zero,dist_zero_right,dist_eq_norm,sub_zero] using mem_ball.mp hd)
  obtain ⟨b,hb⟩ := h _ (ball_subset_ball (min_le_left _ _) hu)
  refine ⟨b,fun t ht a ha hi => ?_⟩
  have ht' := hs' ((x,d-e),t) (mem_ball.mpr ((max_lt (mem_ball.mp hu)
    (mem_ball.mp ht)).trans_le (min_le_right _ _)))
  have hl := hb t (ball_subset_ball (min_le_left _ _) ht) a
    ⟨ha.1,ha.2.trans (min_le_left _ _)⟩ hi
  rw [ht'] at hl
  simpa only [trace,add_sub_cancel] using hl

variable {ι : Type*} [Fintype ι] {m : ℕ} {r : ℝ} {x d : E}

theorem packed (b : Fin m → ℝ) (h : ∀ t ∈ ball (0:ℝ) r, ∀ a ∈ Icc (0:ℝ) r,
    (∀ i, a ≤ |t-b i|) → a * |fderiv ℝ F (x+t • d) d| ≤ ((m:ℝ)+1) * |F (x+t • d)|)
    {t a : ι → ℝ} (ht : ∀ i, t i ∈ ball (0:ℝ) r) (ha : ∀ i, a i ∈ Icc (0:ℝ) r)
    (hg : ∀ i, ((m:ℝ)+1)*|F (x+t i • d)| < a i * |fderiv ℝ F (x+t i • d) d|)
    (hs : ∀ i j, i ≠ j → a i+a j ≤ |t i-t j|) :
    Fintype.card ι ≤ m := by
  have hm (i : ι) : ∃ j, |t i-b j| < a i := by
    by_contra! he
    exact (hg i).not_ge (h _ (ht i) _ (ha i) he)
  choose j hj using hm
  have hi : Function.Injective j := by
    intro i k h
    by_contra hn
    have he := hj i
    rw [h] at he
    exact (hs i k hn).not_gt ((abs_sub_le _ (b (j k)) _).trans_lt
      (add_lt_add he ((abs_sub_comm _ _).trans_lt (hj k))))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j hi

end UniqueCFT.Rigidity.Velocity.Transverse
end
