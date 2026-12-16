module

public import UniqueCFT.Entropy.Roll.Price
public import UniqueCFT.Entropy.Repair.CapParameter

/-! Joint measurability and integrability of the angular rate along
the rolling path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Set MeasureTheory Filter Real

def rate (S : Finset Site → ℝ) (d r b β : ℝ) : ℝ := price S d r b β (rootMean S r)

variable {S : Finset Site → ℝ} {M d r κ b u s β : ℝ}

theorem rate_measurable {X : Type*} [MeasurableSpace X] (h : Submodular S)
    (hm : SiteBound S M) {D R B : X → ℝ} (hd : Measurable D) (hr : Measurable R)
    (hb : Measurable B) (β : ℝ) :
    Measurable (fun x => rate S (D x) (R x) (B x) β) := by
  have hx : Measurable (fun p : X × ℝ => sin p.2 *
      (rootMean S (R p.1) - angular S (D p.1) (R p.1) (B p.1) p.2)) :=
    (measurable_sin.comp measurable_snd).mul
      (((rootMean_antitone h hm).measurable.comp (hr.comp measurable_fst)).sub
        (angular_family S (hd.comp measurable_fst) (hr.comp measurable_fst) (hb.comp measurable_fst)
          measurable_snd))
  exact (hd.mul hr).mul hx.stronglyMeasurable.integral_prod_right.measurable

theorem rate_bound (hm : SiteBound S M) (d r b β : ℝ) :
    |rate S d r b β| ≤ |d*r| * ((M+M) * volume.real (Ioc (β/2) (π-β/2))) := by
  unfold rate price
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro φ _
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
    ((abs_sub _ _).trans (add_le_add (rootMean_abs_le hm _) (angular_bound hm _ _ _ _)))

theorem rate_integrable (h : Submodular S) (hm : SiteBound S M) (hd : 0 < d)
    (hr : 0 < r) (hk : 0 ≤ κ) (hu : u ≤ b) (β : ℝ) :
    IntervalIntegrable (fun s => rate S d (radius d r κ b s) b β) volume u b := by
  have hi := (abs_nonneg _).trans (hm 0 ∅)
  have hx : Measurable (radius d r κ b) := by unfold radius; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
  refine Integrable.of_bound
    (rate_measurable h hm measurable_const hx measurable_const β).aestronglyMeasurable
    (d * radius d r κ b u * ((M+M) * volume.real (Ioc (β/2) (π-β/2)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  apply (rate_bound hm _ _ _ _).trans
  rw [abs_of_pos (mul_pos hd (hr.trans_le (radius_ge hd hk hs.2)))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radius_anti hd hk hs.1.le) hd.le)
    (mul_nonneg (add_nonneg hi hi) measureReal_nonneg)

end UniqueCFT.Entropy.Sweep.Roll
end
