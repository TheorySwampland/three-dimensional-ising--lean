module

public import StressTensor.Affine.Chain
public import StressTensor.Affine.Readout

/-! Passage from a fixed relative width to the actual power width.
The two orders of choices are kept separate: first choose a small
relative width, then take the physical radius to infinity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit StressTensor.Measurement
open scoped Topology

variable {X' : ℝ → ℕ → ℝ → ℝ} {l ω δ τ η κ L : ℝ}

theorem window_to_coarse (h : Regime l ω δ τ)
    (hx : WindowComparison X' η κ) (hη : 0 < η) (hκ : 0 < κ)
    (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C D c : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → ∀ᶠ R : ℝ in atTop, ∀ (t : ℕ) (M : ℝ), Odd t →
      α ≤ (t : ℝ) / R → (t : ℝ) / R ≤ c → (R / t)^ω ≤ M → (t : ℝ) * M ≤ R/16 →
      |X' R t M - X' R (side l R) (cutoff l ω R)| ≤ C * ((t:ℝ)/R)^η + D * R^(-τ) := by
  obtain ⟨B,r,c,hB,hc,hh,hf⟩ := short_of_window hx h.cutoff_pos h.cutoff_lt_one
  have hfac := factor_pos hη
  refine ⟨B * (3 + factor η), B * (2 * (16 * (1/2:ℝ)^(-κ))), c,
    by positivity, by positivity, hc, ?_⟩
  intro α hα
  have hsmall : Tendsto (fun R : ℝ => 2 * R ^ (-l)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop h.width_pos).const_mul 2
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_le_const hα,
    width_bounds h.width_pos h.width_lt_one,
    (width_tendsto h.width_lt_one).eventually (eventually_ge_atTop r)]
    with R hR hu hw hr t M ho ha hb hm hm'
  have hp := zero_lt_one.trans_le hR
  have hst : width l R ≤ t :=
    (div_le_div_iff_of_pos_right hp).mp
      ((width_ratio hp (width_upper h.width_lt_one.le hR)).trans (hu.trans ha))
  have hl := (hw R le_rfl (by linarith)).1
  have he := translation_loss hR hκ ht hl le_rfl
  have hi := hh.compare hf hB hη hκ hR (side_odd l R) ho hr hst hb hm hm'
  refine hi.trans ?_
  rw [side_cast]
  linarith only [mul_le_mul_of_nonneg_left he hB]

theorem window_limit (h : Regime l ω δ τ)
    (hx : WindowComparison X' η κ) (hη : 0 < η) (hκ : 0 < κ)
    (ht : τ ≤ (1-l)*κ - 4*l) (hl : CoarseLimit X' ω L) :
    Tendsto (fun R => X' R (side l R) (cutoff l ω R)) atTop (𝓝 L) := by
  obtain ⟨C,D,c,hC,_,hc,hm⟩ := window_to_coarse h hx hη hκ ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 4 := by positivity
  have hs : Tendsto (fun x : ℝ => C*x^η) (𝓝[>] 0) (𝓝 0) := by
    have hx' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hi := (hx'.rpow_const (Or.inr hη.le)).const_mul C
    simpa only [Real.zero_rpow hη.ne',mul_zero] using hi
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hb' : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ c :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hc)
  obtain ⟨a,ha,hac,hca⟩ := (hh.and (hb'.and (hs.eventually_le_const he))).exists
  obtain ⟨α,hα,M,t,hb⟩ := hl _ he a ha
  have hd : Tendsto (fun R : ℝ => D*R^(-τ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop h.power).const_mul D
  filter_upwards [hb, hm α hα, hd.eventually_le_const he, eventually_gt_atTop 0]
    with R hr hu hv hp
  obtain ⟨ho,h₁,h₂,h₃,h₄,hw⟩ := hr
  have hi := hu (t R) M ho h₁ (h₂.trans hac) h₃ h₄
  have hj := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h₂ hη.le) hC
  rw [Real.dist_eq]
  rw [abs_sub_comm] at hi
  refine (abs_sub_le _ (X' R (t R) M) _).trans_lt ?_
  linarith only [hj,hca,hv,hw,hi,hε]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {K : MixedKernel}
    {j : Channel} {w : PolarizedWindow K j.polarization}

theorem profile_response (h : Regime l ω δ τ)
    (hx : WindowComparison (X ν z w.ρ w.f j.polarization) η κ)
    (hη : 0 < η) (hκ : 0 < κ) (hτ : τ ≤ l * η) (ht : τ ≤ (1-l)*κ - 4*l)
    (hl : CoarseLimit (X ν z w.ρ w.f j.polarization) ω
      (∫ p, polarizedIntegrand K j.polarization w.ρ w.f p)) :
    (profile ν l ω j.polarization).Response ν z w τ :=
  by
    have hc := window_change h hx hη hκ hτ ht
    have ha := window_limit h hx hη hκ ht hl
    exact ⟨hc,ha⟩

end StressTensor.Affine
end
