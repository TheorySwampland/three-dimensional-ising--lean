module

public import UniqueCFT.Selection.Loop.LinearRadial
import Mathlib.Tactic.Linarith

/-! Uniform contact-label averaging at a fixed physical displacement.
The radius remains positive throughout the admissible probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Remote

open Real Set MeasureTheory Entropy Entropy.Sweep

def rate (S : Finset Site → ℝ) (N y c d : ℝ) (z : ℝ × ℝ) :=
  radial S N y c ((z.1-z.2)/2-d)

variable {S : Finset Site → ℝ} {M N T y c v d D ε : ℝ} {z : ℝ × ℝ}

theorem rate_measurable {X : Type*} [MeasurableSpace X]
    {n u : X → ℝ} {p : X → ℝ × ℝ} (hn : Measurable n) (hu : Measurable u)
    (hp : Measurable p) (S : Finset Site → ℝ) (y c : ℝ) :
    Measurable (fun x => rate S (n x) y c (u x) (p x)) :=
  radial_measurable hn (((hp.fst.sub hp.snd).div_const 2).sub hu) S y c

theorem rate_radius (hz : z ∈ contacts) (hd : d ∈ Icc 0 (1/8)) :
    (z.1-z.2)/2-d ∈ Ioc 0 5 := by
  have hr := (contacts_radii hz).2
  exact ⟨by linarith only [hr.1,hd.2],by linarith only [hr.2,hd.1]⟩

theorem rate_nonneg (hs : Submodular S) (hn : 0 < N) (hc : 0 < c)
    (hd : d ∈ Icc 0 (1/8)) (hz : z ∈ contacts) (y : ℝ) :
    0 ≤ rate S N y c d z :=
  radial_nonneg hs hn hc (rate_radius hz hd).1 y

theorem rate_bound (hs : SiteBound S M) (hn : N ∈ Icc 0 D) (hd : d ∈ Icc 0 (1/8))
    (hz : z ∈ contacts) (y c : ℝ) : |rate S N y c d z| ≤ D^2*5*(2*M) :=
  radial_bound hs hn (Ioc_subset_Icc_self (rate_radius hz hd)) y c

theorem rate_integrable (hs : SiteBound S M) (hn : 0 < N) (hd : d ∈ Icc 0 (1/8)) (y c : ℝ) :
    IntegrableOn (rate S N y c d) contacts := by
  have := contacts_finite
  have hm : Measurable (rate S N y c d) :=
    rate_measurable measurable_const measurable_const measurable_id S y c
  apply Integrable.of_bound hm.aestronglyMeasurable (N^2*5*(2*M))
  filter_upwards [ae_restrict_mem (show MeasurableSet contacts from measurableSet_Icc)] with z hz
  rw [Real.norm_eq_abs]
  exact rate_bound hs ⟨hn.le,le_rfl⟩ hd hz y c

theorem rate_le (hs : StripEntropy S M) (hc : 0 < c) (hv : v ∈ Icc (-1:ℝ) 1)
    (hd : d ∈ Icc 0 (1/8)) (hε : 0 ≤ ε)
    (he : (∫ r in Ioc (1/8) 5, radial S (exp T) y c r) ≤ ε) :
    (∫ z in contacts, rate S (exp (T+v)) y c d z) ≤ ε := by
  let F := rate S (exp (T+v)) y c d
  let μ := (volume : Measure ℝ).restrict (Icc (23/8) (25/8))
  let ν := (volume : Measure ℝ).restrict (Icc (7/8) (9/8))
  have hi : Integrable F (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict,Icc_prod_Icc]
    exact rate_integrable hs.site (exp_pos _) hd y c
  have hm : (volume : Measure (ℝ × ℝ)).restrict contacts = μ.prod ν := by
    unfold μ ν
    rw [Measure.prod_restrict,Icc_prod_Icc]
    rfl
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  rw [hm,integral_prod_symm F hi]
  have hj : Integrable (fun Y => ∫ x, F (x,Y) ∂μ) ν := hi.integral_prod_right
  refine (integral_mono_ae hj (integrable_const (2*ε)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with Y hY
    exact radial_x hs hc hv hY hd he
  · change (∫ _ in Icc (7/8:ℝ) (9/8), 2*ε) ≤ ε
    rw [setIntegral_const,volume_real_Icc,smul_eq_mul]
    norm_num
    linarith only [hε]

end UniqueCFT.Selection.Loop.Remote
end
