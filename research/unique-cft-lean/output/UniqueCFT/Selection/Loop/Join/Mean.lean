module

public import UniqueCFT.Selection.Loop.Join.Coordinates
public import UniqueCFT.Selection.Loop.RepairCost
import Mathlib.Tactic.Linarith

/-! A single signed contact is tested on the physical label law.
Its integral is bounded using the area-preserving active coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open MeasureTheory Set Filter Real Entropy Entropy.Repair Entropy.Repair.Join AngularProbe
open UniqueCFT.Geometry
open Entropy.Sweep (Site)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {D M : ℝ} (j : Link)

def price (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (a : RepairAperture P) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  j.cost S (exp u) (innerRadius u z) (capRadius u z) (a.angle ij.1) (Q.cutoff ij z)

def average (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (a : RepairAperture P)
    (i : ℕ) (u : ℝ) (z : ℝ × Ω) :=
  j.slice S (exp u) (a.angle i) (Splice.angle Q i z.2) z.1

private theorem zero_observed {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (h : Measurable f) : Observed 0 f := ⟨h,0,by simp⟩

theorem average_measurable (hm : SiteBound S M) (Q : AngularProbe P Ω)
    (a : RepairAperture P) (i : ℕ) (u : ℝ) : Measurable (average j Q S a i u) := by
  let F (p : (ℝ × Ω) × ℝ) := j.payment S (exp u) (a.angle i) (Splice.angle Q i p.1.2)
    (p.1.1,p.2)
  have hx : Measurable (fun p : (ℝ × Ω) × ℝ => p.1.1) := measurable_fst.fst
  have hc := j.chart_measurable.comp (hx.prodMk measurable_snd)
  have hb : Measurable (fun p : (ℝ × Ω) × ℝ => Splice.angle Q i p.1.2) :=
    (Splice.angle_measurable Q i).comp measurable_fst.snd
  have ha : Measurable F := by
    have he := j.observed_cost hm (Observed.const 0 (exp u)) (zero_observed hc.fst)
      (zero_observed hc.snd) (zero_observed hb) (a.angle i)
    have hh := he.measurable.indicator ((hx.prodMk measurable_snd) measurable_range)
    convert hh using 1
    funext p
    unfold F
    by_cases hp : (p.1.1,p.2) ∈ Repair.Join.range
    · rw [indicator_of_mem (show p ∈ (fun q : (ℝ × Ω) × ℝ => (q.1.1,q.2)) ⁻¹'
        Repair.Join.range from hp),Link.payment,indicator_of_mem hp]
      rfl
    rw [indicator_of_notMem (show p ∉ (fun q : (ℝ × Ω) × ℝ => (q.1.1,q.2)) ⁻¹'
        Repair.Join.range from hp),Link.payment,indicator_of_notMem hp]
  exact ha.stronglyMeasurable.integral_prod_right.measurable

theorem price_integrable (hm : SiteBound S M) (Q : AngularProbe P Ω) (a : RepairAperture P)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) : Integrable (price j Q S a t ij) (Q.law t ij) := by
  have := Q.probability
  have hi : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability (t ij.2) Q.μ
  obtain ⟨hR,hr⟩ := Q.radii t ij
  exact (j.observed_cost hm (Observed.const _ (exp (t ij.2))) hR hr
    (Q.observed_cutoff t ij) (a.angle ij.1)).integrable

theorem price_nonneg (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (a : RepairAperture P)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) : 0 ≤ price j Q S a t ij z :=
  j.cost_nonneg S _ (add_pos (inner_pos _ _) (cap_pos _ _)).le (a.tiny ij.1).pos.le _

theorem price_at (hm : SiteBound S M) (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Splice.Density Q D) (a : RepairAperture P) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (ω : Ω) :
    (∫ z, price j Q S a t ij (z,ω) ∂testedRadii P.a P.b Q.φ Q.χ (t ij.2)) ≤
      D * ∫ s in Icc (1/2:ℝ) 6, average j Q S a ij.1 (t ij.2) (s,ω) := by
  let β := Splice.angle Q ij.1 ω
  let N := exp (t ij.2)
  let u := a.angle ij.1
  have hf := (preserve j).measurable.comp (Splice.measurable_physical (t ij.2))
  have hi := integral_mono_measure (density j hd (t ij.2))
    (.of_forall (j.payment_nonneg S N (a.tiny ij.1).pos.le β))
    ((j.payment_integrable hm N u β).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map hf.aemeasurable (j.payment_measurable hm N u β).aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal hD,smul_eq_mul,j.slice_integral hm] at hi
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hi
  filter_upwards [hl (t ij.2)] with z hz
  have hv : LoopRange (Splice.centered (t ij.2) (z,ω).1) := hz
  rw [Function.comp_apply,Link.payment,indicator_of_mem (inside j (z := (z,ω)) hv),
    Splice.coordinates (z := (z,ω)) hv]
  rw [j.chart_normalized]
  rfl

theorem mean_le (hm : SiteBound S M) (hl : Q.localRadii)
    (hD : 0 ≤ D) (hd : Splice.Density Q D) {a : RepairAperture P} {t : ℕ → ℝ} {ij : ℕ × ℕ}
    (hi : Integrable (average j Q S a ij.1 (t ij.2)) (Splice.testLaw Q)) :
    (∫ z, price j Q S a t ij z ∂Q.law t ij) ≤
      D * ∫ p, average j Q S a ij.1 (t ij.2) p ∂Splice.testLaw Q := by
  have := Q.probability
  have := Q.physical.radii_probability (t ij.2)
  have hp := price_integrable j hm Q a t ij
  unfold AngularProbe.law physicalLaw at hp ⊢
  unfold Splice.testLaw at hi ⊢
  rw [integral_prod_symm _ hp,integral_prod_symm _ hi,←integral_const_mul]
  exact integral_mono hp.integral_prod_right (hi.integral_prod_right.const_mul D)
    (fun ω => price_at j hm hl hD hd a t ij ω)

end UniqueCFT.Selection.Loop.Join
end
