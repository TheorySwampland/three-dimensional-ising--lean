module

public import UniqueCFT.Entropy.Planar.Correction
public import UniqueCFT.Entropy.Contact.SeamReference

/-!
# Two disjoint reference windows

Integrating a pair of window tests against either corrected weight
reduces the answer to the product of the two ring predictions on any
common exterior event. Only bounded real tests are used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v v' n n' r r' e : MeasurableSpace α}
    [m₀ : MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g q q' : α → ℝ}

theorem RecordBound.integral_condition (hf : RecordBound μ n f) (hg : RecordBound μ m₀ g)
    (hn : n ≤ m₀) {A : Set α} (ha : MeasurableSet[n] A) :
    (∫ x in A, (f * g) x ∂μ) = ∫ x in A, (f * μ[g | n]) x ∂μ := by
  have hi := ((hf.mono hn).mul hg).integrable le_rfl
  rw [← setIntegral_condExp hn hi ha]
  exact integral_congr_ae (ae_restrict_of_ae
    (condExp_mul_of_aestronglyMeasurable_left hf.measurable hi (hg.integrable le_rfl)))

theorem Reference.integral_weight (h : Reference μ v n r q)
    (hv : v ≤ m₀) (hn : n ≤ m₀) (hq : RecordBound μ m₀ q)
    (hf : RecordBound μ v f) (hg : RecordBound μ n g)
    {A : Set α} (ha : MeasurableSet[n] A) :
    (∫ x in A, (g * (f * q)) x ∂μ) = ∫ x in A, (g * μ[f | r]) x ∂μ := by
  rw [hg.integral_condition ((hf.mono hv).mul hq) hn ha]
  have he : μ[f * q | n] =ᵐ[μ] μ[f | r] := h _ hf.measurable hf.bound
  exact integral_congr_ae (ae_restrict_of_ae ((EventuallyEq.rfl (f := g)).mul he))

theorem separate_weight
    (h : Reference μ v n r q) (h' : Reference μ v' n' r' q')
    (hq : RecordBound μ m₀ q) (hq' : RecordBound μ m₀ q')
    (hn : n ≤ m₀) (hn' : n' ≤ m₀)
    (hv : v ≤ n') (hv' : v' ≤ n) (hr : r ≤ e) (he : e ≤ n) (he' : e ≤ n')
    (hf : RecordBound μ v f) (hg : RecordBound μ v' g)
    {A : Set α} (ha : MeasurableSet[e] A) :
    (∫ x in A, (f * g * (q * μ[q' | n])) x ∂μ) =
      ∫ x in A, (μ[f | r] * μ[g | r']) x ∂μ := by
  have hfg := ((hf.cond r).mono (hr.trans he)).mul (hg.mono hv')
  have hg' := (hg.mono hv').mul (hq'.cond n)
  have halg : f * g * (q * μ[q' | n]) = (g * μ[q' | n]) * (f * q) := by ac_rfl
  rw [halg, h.integral_weight (hv.trans hn') hn hq hf hg' (he _ ha)]
  have halg' : g * μ[q' | n] * μ[f | r] = μ[f | r] * g * μ[q' | n] := by ac_rfl
  rw [halg', ← hfg.integral_condition hq' hn (he _ ha), mul_assoc]
  exact h'.integral_weight (hv'.trans hn) hn' hq' hg ((hf.cond r).mono (hr.trans he')) (he' _ ha)

end UniqueCFT.Entropy.Planar

end
