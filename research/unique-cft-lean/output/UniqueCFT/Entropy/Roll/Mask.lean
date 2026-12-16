module

public import UniqueCFT.Entropy.Roll.Arm
public import UniqueCFT.Entropy.Inner.Identification

/-! A separated guard is paid for by the masked angular loss itself.
The mask error only has to be small relative to the fixed angular
separation. In particular no unmasked slope estimate is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r t η δ v φ ε : ℝ} {i : Bool} {z : ℂ} {w : ℝ → ℝ}

theorem mask_lower (hm : Mask (angleMask w) ε) (he : ε ≤ δ/4) (hφ : φ ∈ Ioo 0 π)
    (hs : δ/2 ≤ sin φ) : δ/4 ≤ foldedWeight w φ * sin φ := by
  have hx := hm.error 1 zero_lt_one _ (abs_capPoint_im zero_lt_one 0 hφ)
  rw [capPoint_im, chord_capPoint zero_le_one (Ioo_subset_Icc_self hφ), one_mul, div_one] at hx
  unfold foldedWeight
  linarith only [hx, he, hs]

theorem cheap (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hv : 0 < v) (hl : v ≤ δ) (he : r^2 - s^2 ≤ δ*v*s^2/2)
    (hs : StripEntropy S M) (hm : Mask (angleMask w) ε) (he' : ε ≤ δ/4)
    (hz : z ∈ pay s r δ i) :
    δ^2 * ‖z‖^2 * loss S (guard s r t η i) z ≤ 4 * angleMean S ‖z‖ w v := by
  have hr := (mem_shell.mp hz.1).2
  have hp := h.inner.trans_le hr
  have hg := window_guard s r t η i
  have hn := loss_nonneg hs.submod hg (disjoint_left.mp (pay_disjoint h hδ hd i) hz)
  obtain ⟨θ,hsub,hq⟩ := axis_sector h hδ hd hz
  let I := Ioo (θ-δ/2) (θ+δ/2)
  have hI : I ⊆ Ioo 0 π := hsub.trans (Ioo_subset_Ioo (by linarith) (by linarith))
  let C := δ/4 * ‖z‖^2 * loss S (guard s r t η i) z
  let f (φ : ℝ) := foldedWeight w φ * capCharge S ‖z‖ v φ
  have hf : IntegrableOn f (Ioo 0 π) := integrable_charge hs.site hm _ _
  have hu : (∫ _ in I, C) ≤ ∫ φ in I, f φ := by
    apply integral_mono_ae (integrable_const _) (hf.mono_set hI)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    obtain ⟨hsin,q,hzq,hqw⟩ := hq φ hφ
    have hc := mask_lower hm he' (hI hφ) hsin
    have ht : loss S (guard s r t η i) z ≤ capDrop S ‖z‖ v φ := by
      apply loss_rotated hs.submod hs.site hg q hp hv.le (hI hφ) hzq
      intro y hy
      refine short_tube h.inner hδ hv hl he hr ?_ ?_
      · rw [LinearIsometryEquiv.norm_map]
        exact (mem_shell.mp hy.1).1
      rw [LinearIsometryEquiv.norm_map]
      exact hqw y hy
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ht hn
      (mul_nonneg ((show 0 ≤ δ/4 by linarith).trans hc) (sq_nonneg ‖z‖))).trans_eq
    unfold f capCharge
    ring
  have hi : (∫ φ in I, f φ) ≤ angleMean S ‖z‖ w v := by
    refine setIntegral_mono_set hf ?_ (.of_forall fun _ hx => hI hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    exact mul_nonneg (hm.nonneg 1 _) (capCharge_nonneg hs.submod hs.site hp hv.le hφ)
  have hv' := hu.trans hi
  rw [setIntegral_const, volume_real_Ioo, max_eq_left (by linarith : 0 ≤ θ+δ/2-(θ-δ/2)),
    smul_eq_mul] at hv'
  unfold C at hv'
  linarith only [hv']

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
