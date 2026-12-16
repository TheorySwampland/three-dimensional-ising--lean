module

public import UniqueCFT.Entropy.Repair.Parameter
public import UniqueCFT.Geometry.RepairObservedReading
public import UniqueCFT.Geometry.RepairObservedMass

/-! Tests on the jointly varying lattice scale, two radii and angle
cutoff. The only boundedness requirement is at each fixed mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset Site → ℝ}
    {N R r β : Ω → ℝ} {M a : ℝ}

theorem observed_field (hs : Submodular S) (hm : SiteBound S M)
    (hN : Observed μ N) (hR : Measurable R) (hr : Measurable r)
    (hn : ∀ x, 0 < N x) (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (ha : Tiny a) :
    FieldObservation μ (fun x =>
      field hm (chart (mul_pos (hn x) (h₁ x)) (mul_pos (hn x) (h₂ x)) ha) (N x)) := by
  have h₃ : Measurable (fun p : Ω × ℝ => N p.1) := hN.measurable.comp measurable_fst
  refine ⟨measurable_scaledPressure S hN.measurable (hN.measurable.mul hR)
    (hN.measurable.mul hr) (fun x => mul_pos (hn x) (h₁ x)) (fun x => mul_pos (hn x) (h₂ x)) ha,
    ?_, hN.mul (Observed.const μ (stripCeiling S / 2)), ?_⟩
  · exact (h₃.pow_const (2 : ℕ)).mul
      ((rootMean_antitone hs hm).measurable.comp (h₃.mul measurable_snd))
  have hp : 0 ≤ M := (abs_nonneg _).trans (hm 0 ∅)
  obtain ⟨C, _, hc⟩ := hN.nonneg_bound
  refine ⟨C ^ 2 * M, by positivity, ?_⟩
  filter_upwards [hc] with x hx
  have hd : |N x ^ 2| ≤ C ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  constructor
  · intro z
    simp only [field, scaledPressure, abs_mul]
    exact mul_le_mul hd (pressure_bound hm _ _) (abs_nonneg _) (sq_nonneg _)
  intro t
  simp only [field, abs_mul]
  exact mul_le_mul hd (rootMean_abs_le hm _) (abs_nonneg _) (sq_nonneg _)

theorem observed_sample [IsFiniteMeasure μ] (hs : Submodular S) (hm : SiteBound S M)
    (hN : Observed μ N) (hR : Observed μ R) (hr : Observed μ r) (hb : Observed μ β)
    (hn : ∀ x, 0 < N x) (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (ha : Tiny a) :
    (∃ m, RepairTest μ (fun x => (sample hm (hn x) (h₁ x) (h₂ x) ha (β x)).reduced) m) ∧
    Integrable (fun x => (sample hm (hn x) (h₁ x) (h₂ x) ha (β x)).cost) μ := by
  have h := observed_field hs hm hN hR.measurable hr.measurable hn h₁ h₂ ha
  exact ⟨h.test hR hr hb h₁ h₂ a, (h.cost hR hr hb h₁ h₂ a).integrable⟩

end UniqueCFT.Entropy.Repair
end
