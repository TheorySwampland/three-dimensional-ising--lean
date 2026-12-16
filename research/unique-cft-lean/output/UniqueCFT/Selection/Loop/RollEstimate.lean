module

public import UniqueCFT.Selection.Loop.RollSend

/-! Removing the finite-length and finite-speed factors. A single
positive sending speed bounds the fixed-cutoff observable. Only then
are the speed and length chosen for the requested comparison error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real Set Filter
open scoped Topology

namespace RollEstimate

variable {s L κ h ε C : ℝ}

def factor (s L κ h : ℝ) := (1-h*L)*(1-κ/s)/(1+h*L)

theorem factor_le (hs : 0 < s) (hL : 0 ≤ L) (hk : κ ∈ Ioo 0 s) (hh : 0 ≤ h) :
    factor s L κ h ≤ 1 := by
  have hk' := (div_lt_one hs).mpr hk.2
  have hu := div_nonneg hk.1.le hs.le
  have hm := mul_nonneg hh hL
  rw [factor,div_le_one (by positivity)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hk'.le) (sub_le_self _ hm)).trans
    (by linarith only [hm,hu])

theorem small_factor (hs : 0 < s) (L C : ℝ) (hε : 0 < ε) :
    ∃ κ ∈ Ioo (0:ℝ) s, ∀ᶠ h in 𝓝[>] (0:ℝ), (1-factor s L κ h)*C < ε := by
  have h₀ : ContinuousAt (fun z => (1-factor s L z 0)*C) 0 := by
    unfold factor
    fun_prop (disch := norm_num)
  have he : (1-factor s L 0 0)*C < ε := by simpa [factor]
  have ha : ∀ᶠ z in 𝓝[>] (0:ℝ), (1-factor s L z 0)*C < ε :=
    (h₀.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const he
  obtain ⟨κ,hk,ht⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 s from Ioo_mem_nhdsGT hs).and ha).exists
  have hm : ContinuousAt (fun y => (1-factor s L κ y)*C) 0 := by
    unfold factor
    fun_prop (disch := norm_num)
  exact ⟨κ,hk,(hm.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ht⟩

theorem cancel {A B : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hl : h*L < 1) (hε : 0 ≤ ε)
    (he : (1-κ/s)*(h/(1+h*L)*A) ≤ h/(1-h*L)*B + ε*h) :
    factor s L κ h*A ≤ B + ε := by
  have hp := sub_pos.mpr hl
  calc
    _ = ((1-h*L)/h)*((1-κ/s)*(h/(1+h*L)*A)) := by
      unfold factor
      field_simp
    _ ≤ ((1-h*L)/h)*(h/(1-h*L)*B + ε*h) :=
      mul_le_mul_of_nonneg_left he (div_nonneg hp.le hh.le)
    _ = B + (1-h*L)*ε := by field_simp
    _ ≤ _ := add_le_add le_rfl
      (mul_le_of_le_one_left hε (sub_le_self _ (mul_nonneg hh.le hL)))

/-- A finite scalar upper bound and a relative comparison come from
the same finite-length estimates. The receiving cutoff may depend on
the speed, on the length and on the error, but not on the mesh index. -/
theorem remove {A : ℕ → ℝ} {B : ℕ → ℝ → ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hc : ∀ κ ∈ Ioo (0:ℝ) s, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ d ∈ Ioc (0:ℝ) π, ∃ C : ℝ, ∀ᶠ j in atTop,
        (1-κ/s)*(h/(1+h*L)*A j) ≤ C ∧
        (1-κ/s)*(h/(1+h*L)*A j) ≤ h/(1-h*L)*B j d + ε*h) :
    ∀ ε > 0, ∃ d ∈ Ioc (0:ℝ) π, ∀ᶠ j in atTop, A j ≤ B j d + ε := by
  have hb : ∃ C : ℝ, ∀ᶠ j in atTop, A j ≤ C := by
    obtain ⟨h,hh,_,_,K,hK⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
      (hc (s/2) ⟨half_pos hs,half_lt_self hs⟩ 1 zero_lt_one)).exists
    have hu : 0 < 1-s/2/s := sub_pos.mpr ((div_lt_one hs).mpr (half_lt_self hs))
    have hv : 0 < h/(1+h*L) := by positivity
    refine ⟨K / ((1-s/2/s)*(h/(1+h*L))),?_⟩
    filter_upwards [hK] with j hj
    rw [le_div_iff₀ (mul_pos hu hv),mul_comm,mul_assoc]
    exact hj.1
  obtain ⟨C,hC⟩ := hb
  intro ε hε
  obtain ⟨κ,hκ,hk⟩ := small_factor hs L C (half_pos hε)
  obtain ⟨h,hh,hl,hf,d,hd,K,hK⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z
    from self_mem_nhdsWithin).and ((AngularProbe.small_length (show (0:ℝ)<1/2 by norm_num) L).and
    (hk.and (hc κ hκ _ (half_pos hε))))).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [hC,hK] with j hj hj'
  have ht := cancel hL hh (by linarith only [hl] : h*L < 1) (half_pos hε).le hj'.2
  have hm := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (factor_le hs hL hκ hh.le))
  linarith only [ht,hm,hf]

end RollEstimate
end UniqueCFT.Selection.Loop
end
