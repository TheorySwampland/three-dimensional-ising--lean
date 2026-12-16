module

public import UniqueCFT.Selection.Loop.RollIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! Receiving-side estimate. The length for the first front is h times
the weight. The short front uses the fraction u of this length. All
smallness requirements on h are independent of u and the final cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Set Real MeasureTheory Filter Loop Entropy Entropy.Sweep
open scoped Topology NNReal

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M x k h C : ℝ} {L : ℝ≥0}

theorem phase_interval {ψ : ℝ} (hp : ψ ∈ phases) : ψ ∈ Icc (3*π/8) (π/2) := by
  change 3*(π/8) < ψ ∧ ψ ≤ 4*(π/8) at hp
  exact ⟨by linarith only [hp.1],by linarith only [hp.2]⟩

theorem small_length {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h*C ≤ δ := by
  have ht : Tendsto (fun h : ℝ => h*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const C
  exact ht.eventually_le_const hδ

theorem Centered.receiving (hQ : Q.Centered) (H : LoopData P S M)
    (hL : LipschitzWith L Q.weight) (hx : x ∈ Ioc 0 (1/32)) (hk : k ∈ Ioo 0 (x/2)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u ∈ Ioc (0:ℝ) 1, ∀ κ ∈ Ioc (0:ℝ) (k*u), ∀ β ∈ Ioc (0:ℝ) κ, ∀ t,
      (∫ a, Q.frontRead S t x 0 h a ∂Q.rollLaw) ≤
        (∫ a, Q.frontRead S t x k (u*h) a ∂Q.rollLaw) +
        h/(1-h*L)*(Q.column H t).interior β := by
  obtain ⟨C,_,hC⟩ := hQ.weight_bounded
  obtain ⟨δ,hδ,he⟩ := Roll.front_range hx hk.2
  filter_upwards [self_mem_nhdsWithin,small_length hδ C,small_length
    (show (0:ℝ) < 1/8 by norm_num) C, small_length (show (0:ℝ) < 1/2 by norm_num) L]
    with h hh hδ' hC' hl u hu κ hκ β hβ t
  have hh' : 0 ≤ h := le_of_lt hh
  have hk' : k ≤ 1 := by linarith only [hk.2,hx.2]
  have hκ' : κ ≤ 1 := (hκ.2.trans (mul_le_of_le_one_right hk.1.le hu.2)).trans hk'
  have hπ : β ≤ π := by linarith only [hβ.2,hκ',pi_gt_three]
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; exact hx.2
  have hp := mul_nonneg (sub_nonneg.mpr hu.2) hh'
  have hw := mul_le_of_le_one_left hh' (sub_le_self (1:ℝ) hu.1.le)
  have hw' (z) : (1-u)*h*Q.weight z ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right hw (hQ.weight_nonneg z)).trans
      ((mul_le_mul_of_nonneg_left (hC z) hh').trans hC')
  have hr : (1-u)*h*L*κ ≤ h*L :=
    (mul_le_of_le_one_right (mul_nonneg hp L.coe_nonneg) hκ').trans
      (mul_le_mul_of_nonneg_right hw L.coe_nonneg)
  have hs : h*L < 1 := by linarith only [hl]
  have ih := Q.frontRead_integrable S t h hx' zero_le_one
  have is := Q.frontRead_integrable S t (u*h) hx' hk'
  have ia := hQ.arcFlow_integrable H.entropy t β hp hw' (κ := κ)
    (by rwa [abs_of_pos hκ.1])
  have hm : ∀ᵐ a ∂Q.rollLaw, Q.frontRead S t x 0 h a ≤
      Q.frontRead S t x k (u*h) a + Q.arcFlow S t β ((1-u)*h) κ a := by
    filter_upwards [Q.rollLaw_ae] with a ha
    obtain ⟨hR,hr⟩ := contacts_radii ha.2
    have hψ := phase_interval ha.1.2
    have hh₀ := mul_nonneg hh' (hQ.weight_nonneg a.2)
    have hW := (mul_le_mul_of_nonneg_left (hC a.2) hh').trans hδ'
    obtain ⟨h₁,h₂,h₃⟩ := he _ hR _ hr _ hψ _ ⟨hh₀,hW⟩
    have hd := Roll.front_reading H.entropy (exp_pos (t+a.1.1)) hR hr rfl hψ hx hk.1 hu hκ
      ⟨hβ.1.le,hβ.2⟩ ⟨hh₀,h₁⟩ h₂ h₃
    rw [← mul_div_assoc u,← mul_assoc u h,← mul_assoc (1-u) h] at hd
    exact hd
  have hv := integral_mono_ae ih (is.add ia) hm
  simp only [Pi.add_apply,integral_add is ia] at hv
  refine hv.trans (add_le_add le_rfl ?_)
  refine (hQ.rolling_column H t ⟨hβ.1.le,hπ⟩ hL hp hw' ⟨hκ.1.le,hκ'⟩ (hr.trans_lt hs)).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right hw (sub_nonneg.mpr (hr.trans hs.le))).trans
      (div_le_div_of_nonneg_left hh' (sub_pos.mpr hs) (sub_le_sub_left hr _)))
    ((Q.column H t).interior_nonneg ⟨hβ.1,hπ⟩)

end UniqueCFT.Selection.AngularProbe
end
