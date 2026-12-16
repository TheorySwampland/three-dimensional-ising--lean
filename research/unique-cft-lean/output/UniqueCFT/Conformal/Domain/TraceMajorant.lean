module

public import UniqueCFT.Conformal.Domain.TraceTrial
public import UniqueCFT.Conformal.Domain.TraceKernel
public import UniqueCFT.Conformal.Domain.PlaneCellEnergy

/-! A uniform majorant for the approach to a spatial slice. The two
spatial points are kept distinct outside one null set, independently
of both time variables and their mollifier widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Metric QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory

/-- A spatial test and a ball containing its support. -/
structure Placed (u : trials) (p : Place) (r B : ℝ) : Prop where
  pos : 0 < r
  bounded : ∀ x, |u.val x| ≤ B
  support : ∀ x, u.val x ≠ 0 → x ∈ closedBall p r

theorem exists_placed (u : trials) : ∃ r B : ℝ, Placed u 0 r B := by
  have hk : IsCompact (tsupport u.val) := u.property.2
  obtain ⟨r, hr⟩ := hk.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := u.property.2.exists_bound_of_continuous u.property.1.continuous
  refine ⟨|r|+1,B,by positivity,fun x => hB x,fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact (hr x (subset_tsupport _ (Function.mem_support.mpr hx))).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

def pairing (Δ c : ℝ) (u : trials) (z : Place × Place) (t : ℝ × ℝ) :=
  u.val z.1 * u.val z.2 * kernel Δ c (join t.1 z.1) (join t.2 z.2)

def majorant (Δ c : ℝ) (p : Place) (r B : ℝ) (z : Place × Place) :=
  B^2 * |c| * (closedBall (p,p) r).indicator (fun y => ‖y.2-y.1‖ ^ (-2*Δ)) z

theorem spatial_ae : ∀ᵐ z : Place × Place, z.1 ≠ z.2 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
  exact Eventually.of_forall fun x => (volume.ae_ne x).mono fun _ hy => hy.symm

theorem separation {z : Place × Place} (hz : z.1 ≠ z.2) (t : ℝ × ℝ) :
    0 < ‖z.2-z.1‖ ∧ ‖z.2-z.1‖ ≤ radius (join t.2 z.2 - join t.1 z.1) := by
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm), ?_⟩
  have h := (foot_le (join t.2 z.2 - join t.1 z.1)).trans (norm_le_euclidean_radius _)
  rwa [foot_sub, foot_join, foot_join] at h

theorem pairing_continuous (Δ c : ℝ) (u : trials) {z : Place × Place} (hz : z.1 ≠ z.2) :
    Continuous (pairing Δ c u z) := by
  have hc : Continuous (fun t : ℝ × ℝ => radius (join t.2 z.2 - join t.1 z.1)) := by
    have hj : Continuous (fun t : ℝ × ℝ => join t.2 z.2 - join t.1 z.1) :=
      (continuous_join.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_join.comp (continuous_fst.prodMk continuous_const))
    exact (show Continuous radius by unfold radius; fun_prop).comp hj
  exact continuous_const.mul ((hc.rpow_const fun t => Or.inl
    (((separation hz t).1.trans_le (separation hz t).2).ne')).mul continuous_const)

variable {Δ c B r : ℝ} {p : Place} {u : trials}

theorem placed_bound (h : Placed u p r B) (hΔ : 0 ≤ Δ) {z : Place × Place}
    (hz : z.1 ≠ z.2) (t : ℝ × ℝ) :
    |pairing Δ c u z t| ≤ majorant Δ c p r B z := by
  have hn : 0 ≤ majorant Δ c p r B z := mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  by_cases hx : u.val z.1 = 0
  · simpa only [pairing,hx,zero_mul,abs_zero] using hn
  by_cases hy : u.val z.2 = 0
  · simpa only [pairing,hy,mul_zero,zero_mul,abs_zero] using hn
  have hm : z ∈ closedBall (p,p) r := by
    rw [← closedBall_prod_same]
    exact ⟨h.support _ hx, h.support _ hy⟩
  have hs := separation hz t
  have he := Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (show -2*Δ ≤ 0 by linarith)
  have hu : |u.val z.1| * |u.val z.2| ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (h.bounded _) (h.bounded _) (abs_nonneg _) ((abs_nonneg _).trans (h.bounded z.1))
  rw [pairing,kernel,majorant,indicator_of_mem hm,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hs.1.le.trans hs.2) _), mul_right_comm (B ^ 2),mul_assoc (B ^ 2)]
  exact mul_le_mul hu (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (hs.1.le.trans hs.2) _) (abs_nonneg _)) (sq_nonneg _)

theorem majorant_estimate (hlo : 0 ≤ Δ) (hhi : Δ < 1) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Place) (r B : ℝ), 0 < r →
      Integrable (majorant Δ c p r B) ∧
      (∫ z, majorant Δ c p r B z) ≤ (C * B * r^(2-Δ))^2 := by
  obtain ⟨D,hD,h⟩ := cell_energy hlo hhi
  refine ⟨Real.sqrt (|c| * D), Real.sqrt_nonneg _, ?_⟩
  intro p r B hr
  obtain ⟨hi,he⟩ := h p r hr
  refine ⟨((integrable_indicator_iff measurableSet_closedBall).mpr hi).const_mul _, ?_⟩
  unfold majorant
  rw [integral_const_mul, integral_indicator measurableSet_closedBall, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^2 * |c|)).trans_eq (by ring)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
