module

public import UniqueCFT.Entropy.Roll.Mask
public import UniqueCFT.Entropy.Inner.Far.Polar
public import UniqueCFT.Entropy.Inner.Parameter

/-! Integration of the single-guard estimate over the whole annulus.
The radial integral is logarithmic and uses the masked mean. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r t η δ v ε : ℝ} {w : ℝ → ℝ}

def density (S : Finset Site → ℝ) (w : ℝ → ℝ) (v ρ : ℝ) :=
  angleMean S ρ w v / ρ^2

def bill (S : Finset Site → ℝ) (w : ℝ → ℝ) (v s r : ℝ) :=
  ∫ ρ in Ico s r, angleMean S ρ w v / ρ

theorem angle_measurable (h : StripEntropy S M) (hm : Mask (angleMask w) ε) (v : ℝ) :
    Measurable (fun ρ => angleMean S ρ w v) := by
  have hf : Measurable (fun p : ℝ × ℝ =>
      foldedWeight w p.2 * capCharge S p.1 v p.2) :=
    ((measurable_foldedWeight hm).comp measurable_snd).mul
      (measurable_capCharge_params h measurable_fst measurable_const measurable_snd)
  exact hf.stronglyMeasurable.integral_prod_right.measurable

theorem density_measurable (h : StripEntropy S M) (hm : Mask (angleMask w) ε) (v : ℝ) :
    Measurable (density S w v) :=
  (angle_measurable h hm v).div (measurable_id'.pow_const (2:ℕ))

theorem density_bound (hs : SiteBound S M) (hm : Mask (angleMask w) ε) (v ρ : ℝ) :
    |density S w v ρ| ≤ π*(2*M) := by
  have hn := (abs_nonneg _).trans (hs 0 ∅)
  rw [density, abs_div, abs_of_nonneg (sq_nonneg ρ)]
  by_cases hρ : ρ = 0
  · rw [hρ, zero_pow (by decide : 2 ≠ 0), div_zero]
    positivity
  rw [div_le_iff₀ (sq_pos_of_ne_zero hρ)]
  exact (angleMean_abs_le hs hm _ _).trans_eq (by ring)

theorem angle_nonneg (h : StripEntropy S M) (hm : Mask (angleMask w) ε)
    (hv : 0 ≤ v) (hr : 0 < r) : 0 ≤ angleMean S r w v :=
  setIntegral_nonneg measurableSet_Ioo fun _ hφ =>
    mul_nonneg (hm.nonneg 1 _) (capCharge_nonneg h.submod h.site hr hv hφ)

theorem radial (h : Valid s r t η) (hs : StripEntropy S M)
    (hm : Mask (angleMask w) ε) (v : ℝ) :
    (∫ z in shell s r, density S w v ‖z‖) = (2*π) * bill S w v s r := by
  rw [show shell s r = Far.layer s r from rfl,
    Far.layer_polar (f := fun z => density S w v ‖z‖) h.inner h.thick.le ((density_measurable hs hm v).comp measurable_norm)
      (fun _ => density_bound hs.site hm _ _), bill, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro ρ hρ
  have hp := h.inner.trans_le hρ.1
  simp only [Far.capPoint_norm hp, setIntegral_const, volume_real_Ioo, smul_eq_mul,
    max_eq_left (by linarith [pi_pos] : (0:ℝ) ≤ π - -π), density]
  field_simp
  ring

theorem payment_le (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hv : 0 < v) (hl : v ≤ δ) (he : r^2 - s^2 ≤ δ*v*s^2/2)
    (hs : StripEntropy S M) (hm : Mask (angleMask w) ε) (he' : ε ≤ δ/4)
    (i : Bool) :
    δ^2 * payment S s r t η δ i ≤ 8*π * bill S w v s r := by
  have hx := window_pay s r δ i
  have hf := window_guard s r t η i
  have hw : Window (shell s r) := window_annulus _ _
  have : IsFiniteMeasure (volume.restrict (shell s r)) :=
    isFiniteMeasure_restrict.mpr hw.bounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (pay s r δ i)) :=
    isFiniteMeasure_restrict.mpr hx.bounded.measure_lt_top.ne
  have hi : IntegrableOn (loss S (guard s r t η i)) (pay s r δ i) :=
    Integrable.of_bound ((constant hf).measurable_loss S).aestronglyMeasurable (2*M)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact loss_bound hs.site _ _)
  have hj : IntegrableOn (fun z => density S w v ‖z‖) (shell s r) :=
    Integrable.of_bound ((density_measurable hs hm v).comp measurable_norm).aestronglyMeasurable
      (π*(2*M)) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact density_bound hs.site hm _ _)
  have ha : pay s r δ i ⊆ shell s r := fun _ hz => hz.1
  have hu : (∫ z in pay s r δ i, density S w v ‖z‖) ≤
      (∫ z in shell s r, density S w v ‖z‖) := by
    refine setIntegral_mono_set hj ?_ (.of_forall fun _ hz => ha hz)
    filter_upwards [ae_restrict_mem hw.measurable] with z hz
    exact div_nonneg (angle_nonneg hs hm hv.le (h.inner.trans_le (mem_shell.mp hz).2))
      (sq_nonneg _)
  rw [radial h hs hm] at hu
  apply le_trans _ ((mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4 by norm_num)).trans_eq (by ring))
  rw [payment, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) ((hj.mono_set ha).const_mul _)
  filter_upwards [ae_restrict_mem hx.measurable] with z hz
  have hp := h.inner.trans_le (mem_shell.mp hz.1).2
  dsimp only [density]
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hp)]
  exact (show _ = δ^2 * ‖z‖^2 * loss S (guard s r t η i) z by ring).trans_le
    (cheap h hδ hd hv hl he hs hm he' hz)

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
