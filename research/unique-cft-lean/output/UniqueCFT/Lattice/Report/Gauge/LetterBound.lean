module

public import UniqueCFT.Lattice.Report.Gauge.Record
public import UniqueCFT.Lattice.Report.BlockMean

/-! Uniform bounds for conditional readings under an arbitrary record
of the other coarse letters. The comparison constant depends only on
the critical state and the fixed radius within a unit cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D Mixing Filter MeasureTheory

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {r C : ℝ} {z : Site} {I : Finset Site}

theorem Forecast.record_bound (h : Forecast ν D r C) (K : Tags P D) (x : Site → P.menu.A)
    (hz : z ∉ I) {F : Reading} (hf : SpinLocal (inner D z r) F) (hp : ∀ σ, 0 ≤ F σ) :
    weightedMean ν (record K x I) F ≤ C * (∫ σ, F σ ∂ν.val.toMeasure) := by
  obtain ⟨Q,hq,hb,he⟩ := h z F hf
  have hg := record_positive K x I
  rw [weightedMean,div_le_iff₀ (hg.mass_pos ν)]
  simp_rw [mul_comm (record K x I _) (F _)]
  exact integral_le_of_forecast hq hg.support hp (fun σ => (hg.pos σ).le) hb
    (he _ _ hg.support (region_away D hz))

theorem exists_letter_bound (ν : CriticalState) (hr : 0 < r) (hu : r < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ {p : NormalizationTest} {P : Protocol ν p}
      (V : Allowed P D) (z : Site) (I : Finset Site) (x : Site → P.menu.A), z ∉ I →
      ∀ F : Reading, SpinLocal (inner D z r) F → (∀ σ, 0 ≤ F σ) →
        weightedMean ν (Instrument.likelihood V.copies I x) F ≤
          C * (∫ σ, F σ ∂ν.val.toMeasure) := by
  obtain ⟨C,hC,h⟩ := late_forecast ν hr hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with D hd p P V z I x hz F hf hp
  exact hd.record_bound (fun _ => V) x hz hf hp

theorem Forecast.instrument_bound (h : Forecast ν D r C) (V : Allowed P D)
    (x : Site → P.menu.A) (hz : z ∉ I) {B : Type} [Fintype B]
    (J : Instrument B) (hj : J.sites ⊆ inner D z r) (f : B → ℝ) (hp : ∀ y, 0 ≤ f y) :
    (Instrument.conditioned V.copies ν.val I x J).mean f ≤ C * (J.law ν.val).mean f := by
  rw [Instrument.conditioned_mean,Instrument.law_mean]
  exact h.record_bound (fun _ => V) x hz ((J.mean_local f).mono hj)
    (fun σ => (J.kernel σ).mean_nonneg hp)

end UniqueCFT.Report.Gauge
end
