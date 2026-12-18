module

public import StressTensor.Affine.Uniform

/-! Uniform exterior control after taking the fine mesh limit at any
sufficiently small fixed relative width. The sequence of odd widths
may vary with that relative width, and the limiting support margin need
only be strict. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open scoped Topology

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {δ κ ω M q : ℝ} {N : ℕ}

theorem cutoff_cost (hδ : 0 < δ) (hd : δ ≤ 1) (hq : 0 ≤ q) (hu : q ≤ 2/δ)
    (hm : δ^(-ω) ≤ M) (hn : 3 ≤ ω*N) :
    q^3 * M^(-(N:ℝ)) ≤ 8 := by
  have hp := Real.rpow_pos_of_pos hδ (-ω)
  have he := Real.rpow_le_rpow_of_nonpos hp hm (neg_nonpos.mpr (Nat.cast_nonneg N))
  rw [← Real.rpow_mul hδ.le,neg_mul_neg] at he
  have hv := Real.rpow_le_rpow_of_exponent_ge hδ hd hn
  rw [Real.rpow_ofNat] at hv
  have hM := hp.trans_le hm
  refine (mul_le_mul (pow_le_pow_left₀ hq hu 3) (he.trans hv)
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- The same C applies to all sufficiently small positive δ. -/
theorem BoundedCut.fixed (h : BoundedCut ν ρ A κ) (hk : 0 < κ) (hw : 0 < ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ {ι : Type*} {f : Filter ι} {M : ℝ} {R : ι → ℝ} {s : ι → ℕ},
      δ^(-ω) ≤ M → δ*M < 1/16 →
      Tendsto R f atTop → Tendsto s f atTop → (∀ᶠ n in f, Odd (s n)) →
      Tendsto (fun n => (s n : ℝ)/R n) f (𝓝 δ) →
      ∀ᶠ n in f, ∀ T, Outside (R n) T → ∀ G, SpinLocal T G →
        |cut ν ρ A G (R n) (s n) M| ≤ C * size ν G := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3/ω)
  have hn : 3 ≤ ω*N := ((div_lt_iff₀' hw).mp hN).le
  obtain ⟨C,c,hC,hc,hu⟩ := h N
  have hh : Tendsto (fun δ : ℝ => δ^(-ω)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, Real.rpow_neg_eq_inv_rpow] using
      (tendsto_rpow_atTop hw).comp tendsto_inv_nhdsGT_zero
  refine ⟨C*10,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, hh.eventually (eventually_ge_atTop 4),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hc one_pos))]
    with δ hd h₀ h₁ ι f M R s hm hf hR hs ho ht
  have hδ : 0 < δ := hd
  have hd' : δ < min c 1 := h₁
  have hsmall : Tendsto (fun n => (2/δ)^4 * (s n:ℝ)^(-κ)) f (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop hk).comp (tendsto_natCast_atTop_atTop.comp hs)).const_mul
        ((2/δ)^4)
  filter_upwards [hR.eventually (eventually_ge_atTop 1), hs.eventually hu,
    ho, ht.eventually_const_le (half_lt_self hδ), ht.eventually_le_const (lt_min_iff.mp hd').1,
    (ht.mul_const M).eventually_le_const hf,hsmall.eventually_le_const one_pos]
    with n hr hb hodd hlow hhigh hfit htail T hT G hG
  have hp := zero_lt_one.trans_le hr
  have hsp : 0 < (s n:ℝ) := by exact_mod_cast hodd.pos
  have hq : R n / s n ≤ 2/δ := by
    rw [div_le_div_iff₀ hsp hδ]
    linarith only [(le_div_iff₀ hp).mp hlow]
  have hcut : (s n:ℝ)*M ≤ R n/16 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hfit
    linarith only [hfit]
  have h₃ := cutoff_cost hδ (lt_min_iff.mp hd').2.le
    (div_nonneg hp.le hsp.le) hq hm hn
  have h₄ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hp.le hsp.le) hq 4)
    (show 0 ≤ (s n:ℝ)^(-κ) by positivity)).trans htail
  exact (hb hodd (R n) M hr hhigh (h₀.trans hm) hcut T hT G hG).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [h₃,h₄]) hC.le) (size_nonneg ν G))

end StressTensor.Affine
end
