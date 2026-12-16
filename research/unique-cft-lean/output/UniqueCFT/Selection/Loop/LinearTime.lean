module

public import UniqueCFT.Selection.Loop.LinearContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The actual time is allowed to vary with both labels. An enlarged
constant duration suffices for the upper estimate because every radial
loss is nonnegative on this portion of the sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Remote

open Real Set MeasureTheory Entropy Entropy.Sweep

variable {S : Finset Site → ℝ} {M N T y c v d D ε κ u s h C : ℝ}
  {z : ℝ × ℝ} {w : ℝ × ℝ → ℝ}

theorem displacement (hk : κ ∈ Icc 0 1) (hu : u ≤ 1/8)
    (hs : s ∈ Ioc 0 u) : κ*s ∈ Icc 0 (1/8) :=
  ⟨mul_nonneg hk.1 hs.1.le,(mul_le_of_le_one_left hs.1.le hk.2).trans (hs.2.trans hu)⟩

theorem time_integrable (hs : SiteBound S M) (hn : 0 < N) (hk : κ ∈ Icc 0 1)
    (hu : u ≤ 1/8) (hz : z ∈ contacts) (y c : ℝ) :
    IntegrableOn (fun s => rate S N y c (κ*s) z) (Ioc 0 u) := by
  have hm : Measurable (fun s => rate S N y c (κ*s) z) :=
    rate_measurable measurable_const (measurable_const.mul measurable_id) measurable_const S y c
  apply Integrable.of_bound hm.aestronglyMeasurable (N^2*5*(2*M))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
  rw [Real.norm_eq_abs]
  exact rate_bound hs ⟨hn.le,le_rfl⟩ (displacement hk hu ht) hz y c

theorem joint_integrable (hs : SiteBound S M) (hn : 0 < N) (hk : κ ∈ Icc 0 1)
    (hu : u ≤ 1/8) (y c : ℝ) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => rate S N y c (κ*p.2) p.1)
      ((volume.restrict contacts).prod (volume.restrict (Ioc 0 u))) := by
  have := contacts_finite
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => rate S N y c (κ*p.2) p.1) :=
    rate_measurable measurable_const (measurable_const.mul measurable_snd) measurable_fst S y c
  apply Integrable.of_bound hm.aestronglyMeasurable (N^2*5*(2*M))
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (show MeasurableSet (contacts ×ˢ Ioc 0 u)
    from measurableSet_Icc.prod measurableSet_Ioc)] with p ht
  rw [Real.norm_eq_abs]
  exact rate_bound hs ⟨hn.le,le_rfl⟩ (displacement hk hu ht.2) ht.1 y c

theorem time_le (hs : StripEntropy S M) (hc : 0 < c) (hv : v ∈ Icc (-1:ℝ) 1)
    (hk : κ ∈ Icc 0 1) (hu : u ∈ Icc 0 (1/8)) (hε : 0 ≤ ε)
    (he : (∫ r in Ioc (1/8) 5, radial S (exp T) y c r) ≤ ε)
    (hw : ∀ z ∈ contacts, w z ∈ Icc 0 u) :
    (∫ z in contacts, ∫ s in (0:ℝ)..(w z), rate S (exp (T+v)) y c (κ*s) z) ≤ u*ε := by
  let F (p : (ℝ × ℝ) × ℝ) := rate S (exp (T+v)) y c (κ*p.2) p.1
  have := contacts_finite
  have hi := joint_integrable hs.site (exp_pos (T+v)) hk hu.2 y c
  have hz : ∀ᵐ z ∂volume.restrict contacts, z ∈ contacts := ae_restrict_mem measurableSet_Icc
  have hp (z : ℝ × ℝ) (hz : z ∈ contacts) :
      0 ≤ᵐ[volume.restrict (Ioc 0 u)] fun s => F (z,s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
    exact rate_nonneg hs.submod (exp_pos (T+v)) hc (displacement hk hu.2 ht) hz y
  refine (integral_mono_of_nonneg ?_ hi.integral_prod_left ?_).trans ?_
  · filter_upwards [hz] with z h
    rw [intervalIntegral.integral_of_le (hw z h).1]
    exact setIntegral_nonneg measurableSet_Ioc fun s ht =>
      rate_nonneg hs.submod (exp_pos _) hc (displacement hk (le_trans (hw z h).2 hu.2) ht) h y
  · filter_upwards [hz] with z h
    rw [intervalIntegral.integral_of_le (hw z h).1]
    exact setIntegral_mono_set (time_integrable hs.site (exp_pos _) hk hu.2 h y c)
      (hp z h) (Ioc_subset_Ioc le_rfl (hw z h).2).eventuallySubset
  · rw [← integral_prod F hi,integral_prod_symm F hi]
    refine (integral_mono_ae hi.integral_prod_right (integrable_const ε) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
      exact rate_le hs hc hv (displacement hk hu.2 ht) hε he
    rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hu.1,smul_eq_mul]

theorem variable_time (hs : StripEntropy S M) (hc : 0 < c) (hv : v ∈ Icc (-1:ℝ) 1)
    (hk : κ ∈ Icc 0 1) (hC : 0 < C) (hh : 0 ≤ h) (hε : 0 < ε)
    (he : (∫ r in Ioc (1/8) 5, radial S (exp T) y c r) ≤ ε/C)
    (hw : ∀ z ∈ contacts, w z ∈ Icc 0 C ∧ h*w z ≤ 1/8) :
    (∫ z in contacts, ∫ s in (0:ℝ)..(h*w z), rate S (exp (T+v)) y c (κ*s) z) ≤ ε*h := by
  have hu : min (h*C) (1/8) ∈ Icc (0:ℝ) (1/8) :=
    ⟨le_min (mul_nonneg hh hC.le) (by norm_num),min_le_right _ _⟩
  have ht (z : ℝ × ℝ) (hz : z ∈ contacts) : h*w z ∈ Icc 0 (min (h*C) (1/8)) :=
    ⟨mul_nonneg hh (hw z hz).1.1,le_min (mul_le_mul_of_nonneg_left (hw z hz).1.2 hh)
      (hw z hz).2⟩
  have hq := (div_pos hε hC).le
  exact (time_le hs hc hv hk hu hq he (w := fun z => h*w z) ht).trans
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hq).trans_eq (by field_simp))

end UniqueCFT.Selection.Loop.Remote
end
