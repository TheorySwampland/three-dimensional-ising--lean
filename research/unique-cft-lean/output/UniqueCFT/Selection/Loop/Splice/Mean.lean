module

public import UniqueCFT.Selection.Loop.Splice.Sample
import Mathlib.Tactic.Linarith

/-! The original integrated absolute mismatch is at most a fixed
density constant times the average of the total-radius slices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Real MeasureTheory Set Filter Geometry Entropy Entropy.Sweep AngularProbe
open Entropy.Sweep.Splice
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {S : Finset Site → ℝ} {M D : ℝ}
    {Q : AngularProbe P Ω} {t : ℕ → ℝ} {ij : ℕ × ℕ}

theorem price_eq (h : LoopData P S M) (he : ExteriorDecay S) (Q : AngularProbe P Ω)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    Q.upperPrice S t ij z = loss S (exp (t ij.2)) (innerRadius (t ij.2) z)
      (capRadius (t ij.2) z) (Q.cutoff ij z) :=
  (loss_eq h.entropy h.flip he (exp_pos _) (cap_pos _ _) (cap_small _ _)
    ⟨(Q.cutoff_mem ij z).1.le,(Q.cutoff_mem ij z).2.trans_lt h.balance.angle⟩).symm

theorem price_integrable (h : LoopData P S M) (he : ExteriorDecay S) (Q : AngularProbe P Ω)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) : Integrable (Q.upperPrice S t ij) (Q.law t ij) := by
  have := Q.probability
  have hi : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability (t ij.2) Q.μ
  obtain ⟨hR,hr⟩ := Q.radii t ij
  exact ((observed_loss h.entropy.site (Observed.const _ (exp (t ij.2))) hR hr
    (Q.observed_cutoff t ij)).congr (fun z => (price_eq h he Q t ij z).symm)).integrable

theorem price_nonneg (h : LoopData P S M) (he : ExteriorDecay S) (Q : AngularProbe P Ω)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) : 0 ≤ Q.upperPrice S t ij z := by
  rw [price_eq h he]
  exact loss_nonneg S _ (cap_pos _ _).le (add_pos (inner_pos _ _) (cap_pos _ _)).le
    (Q.cutoff_mem _ _).1.le

abbrev Density (Q : AngularProbe P Ω) (D : ℝ) :=
  ∀ u, Measure.map (physical u) (testedRadii P.a P.b Q.φ Q.χ u) ≤ ENNReal.ofReal D • volume

theorem density_exists (hl : Q.localRadii) : ∃ D, 0 ≤ D ∧ Density Q D :=
  density Q.physical hl

theorem price_at (h : LoopData P S M) (he : ExteriorDecay S) (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Density Q D) (t : ℕ → ℝ) (ij : ℕ × ℕ) (ω : Ω) :
    (∫ z, Q.upperPrice S t ij (z,ω) ∂testedRadii P.a P.b Q.φ Q.χ (t ij.2)) ≤
      D * ∫ s in Icc (1/2:ℝ) 6, cost Q S ij.1 (t ij.2) (s,ω) := by
  let β := angle Q ij.1 ω
  let N := exp (t ij.2)
  have hb := (angle_pos Q ij.1 ω).le
  have hi := integral_mono_measure (hd (t ij.2)) (.of_forall (payment_nonneg S N hb))
    ((payment_integrable h.entropy.site N β).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map (measurable_physical _).aemeasurable
    (payment_measurable h.entropy.site N β).aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal hD,smul_eq_mul,slice_integral h.entropy.site] at hi
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hi
  filter_upwards [hl (t ij.2)] with z hz
  have hv : LoopRange (centered (t ij.2) (z,ω).1) := hz
  rw [price_eq h he,payment,indicator_of_mem (mem_region (z := (z,ω)) hv),
    coordinates (z := (z,ω)) hv]
  simp only [add_sub_cancel_right]
  rfl

theorem mean_le (h : LoopData P S M) (he : ExteriorDecay S) (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Density Q D)
    (hi : Integrable (cost Q S ij.1 (t ij.2)) (testLaw Q)) :
    (∫ z, Q.upperPrice S t ij z ∂Q.law t ij) ≤
      D * ∫ p, cost Q S ij.1 (t ij.2) p ∂testLaw Q := by
  have := Q.probability
  have := Q.physical.radii_probability (t ij.2)
  have hp := price_integrable h he Q t ij
  unfold AngularProbe.law physicalLaw at hp ⊢
  unfold testLaw at hi ⊢
  rw [integral_prod_symm _ hp,integral_prod_symm _ hi,←integral_const_mul]
  exact integral_mono hp.integral_prod_right (hi.integral_prod_right.const_mul D)
    (fun ω => price_at h he hl hD hd t ij ω)

end UniqueCFT.Selection.Loop.Splice
end
