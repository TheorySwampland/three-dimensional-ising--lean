module

public import UniqueCFT.Analysis.Rigidity.Velocity.System
public import UniqueCFT.Analysis.Rigidity.Velocity.Rate
import Mathlib.Tactic.Positivity

/-! If simultaneous decrease fails arbitrarily close to the origin,
analytic elimination gives a bad analytic arc. Differentiating that
arc supplies a single velocity that works for every row, with finite
rates that eventually fit below the diverging cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric SignType
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset (E → ℝ)} (h : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0)

include h in
theorem Conditions.arc {γ : ℝ → E × ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Conditions S (γ t) := by
  let p := Prod.fst ∘ γ
  have hp : AnalyticAt ℝ p 0 := analyticAt_fst.comp hγ
  have hz : p 0 = 0 := by simp only [p,Function.comp_apply,h₀,Prod.fst_zero]
  have ht : Tendsto (fun t => (γ t).2) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt.tendsto
    exact (continuous_snd.tendsto (0:E × ℝ)).comp hh
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ f ∈ S, ∃ k : ℝ,
      1 ≤ k ∧ (γ t).2*k ≤ 1 ∧ fderiv ℝ f (p t) ((-2*t) • deriv p t) = -k*f (p t) := by
    apply (eventually_all_finset _).mpr
    intro f hf
    obtain ⟨C,hC,he⟩ := arc_rate hp hz (h f hf).1 (h f hf).2
    have hc := zero_lt_one.trans_le hC
    filter_upwards [he,ht.eventually_le_const (inv_pos.mpr hc)] with t h₁ h₂
    obtain ⟨k,hk,hv⟩ := h₁
    exact ⟨k,hk.1,(mul_le_mul h₂ hk.2 (zero_le_one.trans hk.1)
      (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel₀ hc.ne'),hv⟩
  exact hi.mono fun t ht => ⟨(-2*t) • deriv p t,ht⟩

include h in
theorem Conditions.near (hs : SignSelect (E × ℝ)) :
    ∀ᶠ x in 𝓝 (0:E × ℝ), 0 < x.2 → Conditions S x := by
  obtain ⟨s,ha,hb⟩ := Conditions.detect h
  by_contra hn
  have ht : ∃ᶠ x in 𝓝 (0:E × ℝ), 0 < x.2 ∧ ¬ Conditions S x := by
    simpa only [not_eventually,not_imp] using hn
  obtain ⟨γ,hγ,h₀,he⟩ := hs.invariant (insert Prod.snd s)
    (fun f hf => (Finset.mem_insert.mp hf).elim
      (fun e => by rw [e]; exact analyticAt_snd) (ha f)) (fun x y he hx => by
        refine ⟨sign_eq_one_iff.mp ((he Prod.snd (Finset.mem_insert_self _ _)).symm.trans
          (sign_eq_one_iff.mpr hx.1)),fun hy => hx.2 ?_⟩
        exact hb y x (fun f hf => (he f (Finset.mem_insert_of_mem hf)).symm) hy) ht
  obtain ⟨_,⟨_,h₁⟩,h₂⟩ := (he.and ((Conditions.arc h hγ h₀).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  exact h₁ h₂

theorem simultaneous (hs : SignSelect (E × ℝ)) : Simultaneous E := by
  intro S hS
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff_ball.mp (Conditions.near hS hs)
  let η := min 1 (r/2)
  have hp : 0 < η := lt_min one_pos (half_pos hr)
  have hu : η ≤ 1 := min_le_left _ _
  have hl : η < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  refine ⟨η⁻¹,(one_le_inv₀ hp).mpr hu,?_⟩
  filter_upwards [ball_mem_nhds (0:E) hr] with x hx
  have hm : (x,η) ∈ ball (0:E × ℝ) r := by
    rw [← ball_prod_same]
    exact ⟨hx,by rw [mem_ball,Real.dist_eq,Prod.snd_zero,sub_zero,abs_of_pos hp]; exact hl⟩
  obtain ⟨V,hv⟩ := ht _ hm hp
  refine ⟨V,fun f hf => ?_⟩
  obtain ⟨k,hk,he,hd⟩ := hv f hf
  have hkl : k ≤ η⁻¹ := by
    rw [← one_div,le_div_iff₀ hp,mul_comm]
    exact he
  exact ⟨k,⟨hk,hkl⟩,hd⟩

end UniqueCFT.Rigidity.Velocity
end
