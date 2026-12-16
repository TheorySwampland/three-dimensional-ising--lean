module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerChart
public import UniqueCFT.Analysis.Rigidity.Velocity.Angles
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed

/-! A single velocity controls every power ratio up to a fixed
degree, allowing the containing chart to shrink with the degree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

abbrev RatioProfile (E ι : Type*) (m : ℕ) := (ι × ι → E) × (Pair ι m → ℝ)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {F : E → ℝ} {ε C : ℝ} {m : ℕ}

def ratioProfile (p : ι → E) : RatioProfile E ι m := (directions p,ratios p)

theorem ratioProfile_mem (p : ι → E) : ratioProfile (m := m) p ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le (mem_closedBall_zero_iff.mp (directions_mem p))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun a => ?_))
  have h := scaleRatio_mem (show 0 ≤ length p a.1 from pow_nonneg (sq_nonneg _) _)
    (show 0 ≤ length p a.2 from pow_nonneg (sq_nonneg _) _)
  change ‖scaleRatio (length p a.1) (length p a.2)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

variable [FiniteDimensional ℝ E]

theorem local_ordered_angles (hs : Simultaneous (Chart E ι m))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (q : RatioProfile E ι m) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:ι → E),q), ratioProfile z.1 = z.2 →
      ∃ V : ι → E, Linked F C ε z.1 V ∧ Ordered m z.1 V := by
  let Z := (ι → E) × RatioProfile E ι m
  let center : Z := (0,q)
  let lift : Z → Chart E ι m × (ι × ι → E) :=
    fun z => ((z.1,z.2.2 - q.2),z.2.1)
  have hc : Continuous lift :=
    (continuous_fst.prodMk (continuous_snd.snd.sub continuous_const)).prodMk continuous_snd.fst
  have ht : Tendsto lift (𝓝 center) (𝓝 (0,q.1)) :=
    hc.tendsto' _ _ (by simp [lift,center])
  obtain ⟨C,hC,h⟩ := local_angles hs (position (E := E) (ι := ι) (m := m)) hF hz hn hε (probes E q.2) (analytic_probes (E := E) q.2) q.1
  have hk : ∀ᶠ z in 𝓝 center, ∀ a, safeRatio C 1 1 (q.2 a) (z.2.2 a) :=
    eventually_all.mpr fun a =>
      (show Tendsto (fun z : Z => z.2.2 a) (𝓝 center) (𝓝 (q.2 a)) from
        ((continuous_apply a).comp continuous_snd.snd).tendsto _).eventually
          (near_ratio zero_lt_one zero_lt_one _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h,hk] with z hv hz hr
  obtain ⟨V,hV,hf⟩ := hv (congrArg Prod.fst hr)
  exact ⟨V.1,hV,ordered (lift z).1 V q.2 z.2.2 hz (congrArg Prod.snd hr) rfl hf⟩

theorem profiled_angles (hs : Simultaneous (Chart E ι m))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      Linked F C ε p V ∧ Ordered m p V := by
  let := FiniteDimensional.proper ℝ (RatioProfile E ι m)
  let P := fun C (p : ι → E) (q : RatioProfile E ι m) => ratioProfile p = q →
    ∃ V : ι → E, Linked F C ε p V ∧ Ordered m p V
  have hm : ∀ C D p q, C ≤ D → P C p q → P D p q := by
    intro C D p q h hq he
    obtain ⟨V,hV,h₁⟩ := hq he
    exact ⟨V,hV.mono h,h₁⟩
  obtain ⟨C,hC,h⟩ := compact_parameter (a := (0:ι → E))
    (isCompact_closedBall (0:RatioProfile E ι m) 1) P hm (fun q _ => local_ordered_angles hs hF hz hn hε q)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨V,hV,h₁⟩ := hp _ (ratioProfile_mem (m := m) p) rfl
  exact ⟨V,hV,h₁⟩

theorem ordered_ball (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ V : ι → E, Linked F C ε p V ∧ Ordered m p V := by
  have hs := simultaneous (sign_select (Chart E ι m × ℝ))
  obtain ⟨C,hC,h⟩ := profiled_angles hs hF hz hn hε
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  exact ⟨C,hC,r,hr,fun p hp => ht (mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => mem_closedBall_zero_iff.mp (hp i)))⟩

end UniqueCFT.Rigidity.Velocity.Power
end
