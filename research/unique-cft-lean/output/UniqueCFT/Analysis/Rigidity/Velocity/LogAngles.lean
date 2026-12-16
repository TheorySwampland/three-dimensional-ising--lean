module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedAngles
public import UniqueCFT.Analysis.Rigidity.Velocity.LogRatio

/-! One-sided Lipschitz estimates in logarithmic scale for every pair
of nonzero chords. The modulus survives compactification of the family
of ratio charts, since the chart-dependent cut has disappeared. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε C : ℝ} {p V : ι → E}

def LogRates (ε : ℝ) (p V : ι → E) : Prop :=
  ∀ a b, 0 < ‖chord p a‖ → 0 < ‖chord p b‖ →
    rate (chord p a) (chord V a) ≤ rate (chord p b) (chord V b) + ε +
      ε * max (Real.log ‖chord p b‖ - Real.log ‖chord p a‖) 0

theorem OrderedRates.to_log (h : OrderedRates ε (Real.exp (-C / ε)) p V)
    (hε : 0 < ε) (hv : Linked F C ε p V) : LogRates ε p V := by
  intro a b ha hb
  rcases le_total ‖chord p a‖ ‖chord p b‖ with hle|hle
  · exact log_ratio_bound hε ha hb (hv.bounds a) (hv.bounds b) (h a b ha hle).2.2
  exact (h b a hb hle).1.trans (le_add_of_nonneg_right (mul_nonneg hε.le (le_max_right _ _)))

variable [Fintype ι] [FiniteDimensional ℝ E]

open RatioChart in
theorem local_log_angles (hs : Simultaneous (RatioChart E ι))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (q : RatioProfile E ι) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:ι → E),q), ratioProfile z.1 = z.2 →
      ∃ V : ι → E, Linked F C ε z.1 V ∧ LogRates ε z.1 V := by
  let Z := (ι → E) × RatioProfile E ι
  let center : Z := (0,q)
  let lift : Z → RatioChart E ι × (ι × ι → E) :=
    fun z => ((z.1,z.2.2 - q.2),z.2.1)
  have hc : Continuous lift :=
    (continuous_fst.prodMk (continuous_snd.snd.sub continuous_const)).prodMk continuous_snd.fst
  have ht : Tendsto lift (𝓝 center) (𝓝 (0,q.1)) :=
    hc.tendsto' _ _ (by simp [lift,center])
  obtain ⟨C,hC,h⟩ := local_angles hs (position (E := E) (ι := ι)) hF hz hn hε
    (tests E q.2) (analytic (E := E) q.2) q.1
  have hk : ∀ᶠ z in 𝓝 center, ∀ a, logSafe C ε (q.2 a) (z.2.2 a) :=
    eventually_all.mpr fun a =>
      (show Tendsto (fun z : Z => z.2.2 a) (𝓝 center) (𝓝 (q.2 a)) from
        ((continuous_apply a).comp continuous_snd.snd).tendsto _).eventually
          (near_log_ratio hε _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h,hk] with z hv hz hr
  obtain ⟨V,hV,hf⟩ := hv (congrArg Prod.fst hr)
  refine ⟨V.1,hV,OrderedRates.to_log ?_ hε hV⟩
  exact ordered (lift z).1 V q.2 z.2.2 hε hz (congrArg Prod.snd hr) rfl hf

theorem log_angles (hs : Simultaneous (RatioChart E ι))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      Linked F C ε p V ∧ LogRates ε p V := by
  let := FiniteDimensional.proper ℝ (RatioProfile E ι)
  let P := fun C (p : ι → E) q => ratioProfile p = q →
    ∃ V : ι → E, Linked F C ε p V ∧ LogRates ε p V
  have hm : ∀ C D p q, C ≤ D → P C p q → P D p q := by
    intro C D p q h hq he
    obtain ⟨V,hV,h₁⟩ := hq he
    exact ⟨V,hV.mono h,h₁⟩
  obtain ⟨C,hC,h⟩ := compact_parameter (a := (0:ι → E))
    (isCompact_closedBall (0:RatioProfile E ι) 1) P hm (fun q _ => local_log_angles hs hF hz hn hε q)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  exact hp _ (ratioProfile_mem p) rfl

theorem log_ball (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ V : ι → E, Linked F C ε p V ∧ LogRates ε p V := by
  have hs := simultaneous (sign_select (RatioChart E ι × ℝ))
  obtain ⟨C,hC,h⟩ := log_angles hs hF hz hn hε
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  exact ⟨C,hC,r,hr,fun p hp => ht (mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => mem_closedBall_zero_iff.mp (hp i)))⟩

end UniqueCFT.Rigidity.Velocity
end
