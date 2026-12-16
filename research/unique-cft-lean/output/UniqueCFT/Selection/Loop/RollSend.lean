module

public import UniqueCFT.Selection.Loop.RollReceive
public import UniqueCFT.Selection.Loop.LinearLaw
public import UniqueCFT.Entropy.Roll.LinearCurve

/-! Sending-side estimate with a fixed positive cutoff. Its only
additive error is the averaged remote payment on the original mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Set Real MeasureTheory Filter Loop Entropy Entropy.Sweep
open scoped Topology NNReal

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M β κ x η y : ℝ} {L : ℝ≥0}

theorem Centered.sending (hQ : Q.Centered) (H : LoopData P S M)
    (hL : LipschitzWith L Q.weight) (hκ : κ ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 π)
    (ha : 0 < η) (he : κ+η < sin (β/2)) (hx : x ∈ Ioc 0 (κ/2048)) (hy : 0 < y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      (1-κ/sin (β/2))*(h/(1+h*L)*(Q.column H t).interior β) ≤
        (∫ a, Q.linearRead S t x κ h a ∂Q.rollLaw) +
        ∫ a, Remote.bill S t y η κ h Q a ∂Q.rollLaw := by
  obtain ⟨C,_,hC⟩ := hQ.weight_bounded
  obtain ⟨δ,hδ,ht⟩ := Roll.linearCurve H.entropy hκ hβ ha he hx
  filter_upwards [self_mem_nhdsWithin,small_length hδ C,small_length
    (show (0:ℝ) < 1/8 by norm_num) C, small_length (show (0:ℝ) < 1/2 by norm_num) L,
    small_length (show 0 < y/8 by positivity) C]
    with h hh hδ' hC' hl hy' t
  have hh' : 0 ≤ h := le_of_lt hh
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  have hw (z) : h*Q.weight z ≤ 1/8 := (mul_le_mul_of_nonneg_left (hC z) hh').trans hC'
  have hk := Ioo_subset_Icc_self hκ
  have hr := mul_le_of_le_one_right (mul_nonneg hh' L.coe_nonneg) hk.2
  have hs : h*L*κ < 1 := hr.trans_lt (by linarith only [hl])
  have hi := Q.linearRead_integrable S t h hx' hk.1
  have ib := Remote.bill_integrable H.entropy hQ hC hk hh' hC' t y η
  have ia := hQ.arcFlow_integrable H.entropy t β hh' hw (κ := -κ)
    (by rw [abs_neg,abs_of_pos hκ.1]; exact hk.2)
  have hm : ∀ᵐ a ∂Q.rollLaw, (1-κ/sin (β/2))*Q.arcFlow S t β h (-κ) a ≤
      Q.linearRead S t x κ h a + Remote.bill S t y η κ h Q a := by
    filter_upwards [Q.rollLaw_ae] with a ha'
    obtain ⟨hR,hr⟩ := contacts_radii ha'.2
    have hψ := phase_interval ha'.1.2
    have hh₀ := mul_nonneg hh' (hQ.weight_nonneg a.2)
    have hW := mul_le_mul_of_nonneg_left (hC a.2) hh'
    have he' := ht _ (exp_pos (t+a.1.1)) _ hR _ hr _ hψ _ ⟨hh₀,hW.trans hδ'⟩ y (by
      linarith only [hW,hy',hy,mul_le_mul_of_nonneg_left hr.1 hy.le])
    simp only [arcFlow,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
    exact he'
  have hv := integral_mono_ae (ia.const_mul (1-κ/sin (β/2))) (hi.add ib) hm
  simp only [Pi.add_apply,integral_add hi ib,integral_const_mul] at hv
  refine le_trans ?_ hv
  have hg : 0 < sin (β/2) := (add_pos hκ.1 ha).trans he
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one hg).mpr (by linarith only [ha,he])))
  have ht' := hQ.linear_column H t (Ioo_subset_Icc_self hβ) hL hh' hw hk hs
  have hp : 0 < 1+h*L*κ := by have := hκ.1; positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh' hp (add_le_add_right hr _))
    ((Q.column H t).interior_nonneg (Ioo_subset_Ioc_self hβ))) ?_
  simp only [arcFlow,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  exact ht'

end UniqueCFT.Selection.AngularProbe
end
