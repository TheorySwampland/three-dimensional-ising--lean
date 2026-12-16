module

public import UniqueCFT.Entropy.Loop.ForceObservation

/-! Fixed-mesh integrability of all six single-wing readings follows
from bounded radii. Exceptional labels are allowed because the matching
is asserted only almost everywhere under the test law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real MeasureTheory Filter Geometry ArcLoop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset Site → ℝ} {M η C β : ℝ} {N R r : Ω → ℝ}

theorem observed_straight (h : StripEntropy S M) (hr : Observed μ r) (hp : ∀ x, 0 < r x) :
    Observed μ (fun x => straightLog S (log (r x))) := by
  obtain ⟨K,hK⟩ := ((Observed.const μ (2*M)).mul (hr.mul hr)).bounded
  refine ⟨h.measurable_straight.comp (measurable_log.comp hr.measurable),K,?_⟩
  filter_upwards [hK] with x hx
  rw [abs_of_nonneg (h.straight_nonneg _)]
  have hu := h.straight_le (log (r x))
  rw [exp_log (hp x),sq] at hu
  exact hu.trans ((le_abs_self _).trans hx)

theorem observed_anchor (h : StripEntropy S M) (hn : Observed μ N)
    (hR : Observed μ R) (hr : Observed μ r) (hp : 0 ≤ β) :
    Observed μ (fun x => anchorCost S (N x) (R x) (r x) β) :=
  (hR.add hr).mul ((capAverage h hn hR.measurable hr (Observed.const μ β) measurable_id').sub
    (observed_moment h hn hr hR.measurable (Observed.const μ β)
      (fun _ => hp) measurable_sin abs_sin_le_one)).absolute

theorem observed_potential (h : StripEntropy S M) (hf : ForceControl (force S) η C)
    (hR : Observed μ R) (hr : Observed μ r) (hR' : ∀ x, 0 < R x) (hr' : ∀ x, 0 < r x)
    (hb : β ∈ Ioc 0 η) :
    Observed μ (fun x => diskForce S (R x) (r x) β) :=
  ((h.observed_disk hR hR').add (h.observed_disk hr hr')).half.add
    ((Observed.const μ π).mul (hf.observed hR hr measurable_const hR' hr'
      (Eventually.of_forall fun _ => hb)))

theorem average [IsFiniteMeasure μ] (h : StripEntropy S M) (g : Balance S η)
    (hf : ForceControl (force S) η C) (hn : Observed μ N) (hR : Observed μ R)
    (hr : Observed μ r) (hn' : ∀ x, 0 < N x) (hR' : ∀ x, 0 < R x)
    (hr' : ∀ x, 0 < r x) (hb : β ∈ Ioc 0 η) (hp : β ≤ π / 2)
    {q : Ω → SingleWing ℂ} (hq : ∀ᵐ x ∂μ, Physical (q x) S (N x) (R x) (r x) β) :
    SingleWing.Average μ q := by
  have hx := hn.mul hR
  have hy := hn.mul hr
  have ho := hn.mul (hR.add ((Observed.const μ 2).mul hr))
  have hx' (x) := mul_pos (hn' x) (hR' x)
  have hy' (x) := mul_pos (hn' x) (hr' x)
  have ho' (x) := mul_pos (hn' x) (add_pos (hR' x) (mul_pos two_pos (hr' x)))
  refine ⟨(observed_potential h hf hx hy hx' hy' hb).integrable.congr ?_,
    (observed_separation h hx hy hx' hy').integrable.congr ?_,
    ((h.observed_disk hy hy').sub (h.observed_disk ho ho')).integrable.congr ?_,
    (observed_straight h hy hy').integrable.congr ?_,
    (observed_anchor h hn hR hr hb.1.le).integrable.congr ?_,
    (observed_payment h g hf hy hx hy' hx' hb hp).integrable.congr ?_⟩
  · exact hq.mono fun _ hw => hw.potential.symm
  · exact hq.mono fun _ hw => hw.separated.symm
  · exact hq.mono fun _ hw => hw.gap.symm
  · exact hq.mono fun _ hw => hw.straight.symm
  · exact hq.mono fun _ hw => hw.anchor.symm
  · exact hq.mono fun _ hw => hw.work.symm

end UniqueCFT.Entropy.Sweep.Shoulder
end
