module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleLog

/-! A local chart around the shape of every group and the limiting
ratios of the radii. Both the affine errors and the rate errors
are made small inside that chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter
open scoped Topology Classical

abbrev LogProfile (E I J : Type*) := (I → J → E) × (I × I → ℝ)

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [Fintype J] {F : E → ℝ} {C ε : ℝ}

theorem log_build (z v : LogCloud E I J) (q : I → J → E) (c t : I × I → ℝ)
    (hε : 0 < ε) (hr : ∀ i, 0 < z.1.1.2 i)
    (hs : ∀ a, logSafe C ε (c a) (t a))
    (ht : fractions z.1.1.2 = t) (hc : z.2 = t-c)
    (he : C * ‖z.1.2‖ ≤ ε)
    (hm : ∀ i, tracks F C (q i) (logSelect i z) (logSelect i v))
    (hf : ∀ f ∈ radiusTests logRadius logOffset c,
      ∃ d ∈ Icc (1:ℝ) C, fderiv ℝ f z v = -d*f z) :
    logFits F C ε z.1.1.1 z.1.1.2
      (fun i j => z.1.1.1 + z.1.1.2 i • (q i j+z.1.2 i j)) := by
  unfold tracks at hm
  choose k hk hv hm using hm
  refine ⟨v.1.1.1,k,fun i => ?_,order_rates z v c t k hε hr hs ht hc hk hv hf⟩
  have hb : C * ‖z.1.2 i‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm z.1.2 i)
      (zero_le_one.trans ((hk i).1.trans (hk i).2))).trans he
  exact build_center (q i) (logSelect i z) (logSelect i v)
    (hk i) (hr i).le hb (hv i) (hm i)

theorem local_log_scales [FiniteDimensional ℝ E] (hs : Simultaneous (LogCloud E I J))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε)
    (q : LogProfile E I J) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:E × (I → ℝ)),q),
      (∀ i, 0 < z.1.2 i) → fractions z.1.2 = z.2.2 →
      logFits F C ε z.1.1 z.1.2 (fun i j => z.1.1+z.1.2 i • z.2.1 i j) := by
  let Z := (E × (I → ℝ)) × LogProfile E I J
  let o : Z := (0,q)
  let d : Z → LogCloud E I J := fun z => ((z.1,z.2.1-q.1),z.2.2-q.2)
  have hd : Continuous d :=
    (continuous_fst.prodMk (continuous_snd.fst.sub continuous_const)).prodMk
      (continuous_snd.snd.sub continuous_const)
  have hd' : Tendsto d (𝓝 o) (𝓝 0) := hd.tendsto' _ _ (by simp [o,d])
  obtain ⟨C,hC,h⟩ := joint_clouds hs hF hz hn q.1 logSelect _
    (radiusTests_analytic logRadius logOffset q.2)
  have hv : ∀ᶠ z in 𝓝 (0:LogCloud E I J), C * ‖z.1.2‖ ≤ ε :=
    (continuous_const.mul continuous_fst.snd.norm).continuousAt.tendsto.eventually_le_const
      (show C * ‖(0:LogCloud E I J).1.2‖ < ε by simpa using hε)
  have hl : ∀ᶠ z in 𝓝 o, ∀ a, logSafe C ε (q.2 a) (z.2.2 a) :=
    eventually_all.mpr fun a =>
      (show Tendsto (fun z : Z => z.2.2 a) (𝓝 o) (𝓝 (q.2 a)) from
        ((continuous_apply a).comp continuous_snd.snd).tendsto _).eventually
          (near_log_ratio hε _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hd'.eventually h,hd'.eventually hv,hl] with z h₁ h₂ h₃ hr ht
  obtain ⟨v,hm,hf⟩ := h₁
  have hb := log_build (d z) v q.1 q.2 z.2.2 hε hr h₃ ht rfl h₂ hm hf
  simpa only [d,Pi.sub_apply,add_sub_cancel] using hb

end UniqueCFT.Rigidity.Velocity.Ball
end
