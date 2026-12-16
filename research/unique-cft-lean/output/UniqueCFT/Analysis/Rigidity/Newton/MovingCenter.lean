module

public import UniqueCFT.Analysis.Rigidity.Newton.Solves
import Mathlib.Tactic.Positivity

/-! Around a root of order m+1 the angular derivative of order m
has a unique zero. Its graph is the moving center on the full
parameter neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} {u : ℝ} {m : ℕ}

theorem moving_center [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f (a,u))
    (hz : jet f m (a,u) = 0) (hn : jet f (m+1) (a,u) ≠ 0) :
    ∃ b : E → ℝ, AnalyticAt ℝ b a ∧ b a = u ∧
      (∀ᶠ x in 𝓝 a, coeff (shifted b f) m x = 0) ∧
      (∀ᶠ z in 𝓝 (a,u), jet f m z = 0 → z.2 = b z.1) := by
  let c : E → ℝ := fun _ => u
  let g := shifted c f
  have hc : AnalyticAt ℝ c a := analyticAt_const
  have he : AnalyticAt ℝ f (a,c a+0) := by rwa [add_zero]
  have hg : AnalyticAt ℝ g (a,0) := analytic_shifted he hc
  have h₀ : jet g m (a,0) = 0 := by
    rw [jet_shifted (z := (a,0)) he hc,add_zero]
    exact hz
  have h₁ : normal (jet g m) (a,0) ≠ 0 := by
    change jet g (m+1) (a,0) ≠ 0
    rw [jet_shifted (z := (a,0)) he hc,add_zero]
    exact hn
  obtain ⟨d,hd,h₀,hg',hu⟩ := solve (analytic_jet hg m) h₀ h₁
  let b : E → ℝ := fun x => u + d x
  have hb : AnalyticAt ℝ b a := analyticAt_const.add hd
  have hba : b a = u := by simp [b,h₀]
  have ht : Tendsto (fun y : E => (y,b y)) (𝓝 a) (𝓝 (a,u)) := by
    rw [← hba]
    exact tendsto_id.prodMk_nhds hb.continuousAt.tendsto
  have ht' : Tendsto (fun z : E × ℝ => (z.1,z.2-u)) (𝓝 (a,u)) (𝓝 (a,0)) := by
    simpa only [sub_self] using (continuous_fst.tendsto (a,u)).prodMk_nhds
      ((continuous_snd.tendsto (a,u)).sub (tendsto_const_nhds (x := u)))
  refine ⟨b,hb,hba,?_,?_⟩
  · filter_upwards [hg',hb.eventually_analyticAt,ht.eventually hf.eventually_analyticAt]
      with x hx hb' hf'
    have hfx : AnalyticAt ℝ f (x,b x+0) := by rwa [add_zero]
    have hj := jet_shifted (z := (x,0)) hfx hb' m
    rw [jet_eq_factorial (analytic_shifted hfx hb'),add_zero] at hj
    have hk := jet_shifted (z := (x,d x)) (b := c) hf' analyticAt_const m
    have hh : jet f m (x,b x) = 0 := hk.symm.trans hx
    rw [hh] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by positivity)
  filter_upwards [ht'.eventually hu,hf.eventually_analyticAt] with z hh hf' h
  have hx : AnalyticAt ℝ f (z.1,c z.1 + (z.2-u)) := by
    change AnalyticAt ℝ f (z.1,u + (z.2-u))
    rwa [add_sub_cancel]
  have hj := jet_shifted (z := (z.1,z.2-u)) hx (b := c) analyticAt_const m
  change jet g m (z.1,z.2-u) = jet f m (z.1,u+(z.2-u)) at hj
  rw [add_sub_cancel,Prod.mk.eta,h] at hj
  change z.2 = u+d z.1
  rw [hh hj,add_sub_cancel]

theorem jet_at_center {b : E → ℝ} (hb : AnalyticAt ℝ b a)
    (hf : AnalyticAt ℝ f (a,b a)) (j : ℕ) :
    jet f j (a,b a) = (j.factorial:ℝ) * coeff (shifted b f) j a := by
  have he : AnalyticAt ℝ f (a,b a+0) := by rwa [add_zero]
  have hj := jet_shifted (z := (a,0)) he hb j
  rw [jet_eq_factorial (analytic_shifted he hb),add_zero] at hj
  exact hj.symm

theorem center_collar {b : E → ℝ} (hb : AnalyticAt ℝ b a)
    (hf : AnalyticAt ℝ f (a,b a)) (hn : jet f (m+1) (a,b a) ≠ 0) :
    ∀ᶠ z in 𝓝 (a,b a), (∀ j < m+1, coeff (shifted b f) j z.1 = 0) →
      f z = 0 → z.2 = b z.1 := by
  have he : AnalyticAt ℝ f (a,b a+0) := by rwa [add_zero]
  have hg : AnalyticAt ℝ (shifted b f) (a,0) := analytic_shifted he hb
  have ht : Tendsto (fun z : E × ℝ => (z.1,z.2-b z.1)) (𝓝 (a,b a)) (𝓝 (a,0)) := by
    have ht' := hb.continuousAt.tendsto.comp (continuous_fst.tendsto (a,b a))
    simpa only [Function.comp_def,sub_self] using (continuous_fst.tendsto (a,b a)).prodMk_nhds
      ((continuous_snd.tendsto (a,b a)).sub ht')
  have ht' : Hadamard.tail (shifted b f) (m+1) (a,0) ≠ 0 := by
    rw [jet_at_center hb hf] at hn
    exact right_ne_zero_of_mul hn
  filter_upwards [ht.eventually (Hadamard.expansion hg (m+1)),
    ht.eventually ((analytic_tail hg (m+1)).continuousAt.eventually_ne ht')] with z hx hu hl hz
  rw [Finset.sum_eq_zero (fun j hj => by rw [hl j (Finset.mem_range.mp hj),smul_zero]),
    zero_add,smul_eq_mul] at hx
  have hz' : shifted b f (z.1,z.2-b z.1) = 0 := by
    simp only [shifted,add_sub_cancel,Prod.mk.eta,hz]
  rw [hz'] at hx
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx.symm).resolve_right hu))

end UniqueCFT.Rigidity.Newton
end
