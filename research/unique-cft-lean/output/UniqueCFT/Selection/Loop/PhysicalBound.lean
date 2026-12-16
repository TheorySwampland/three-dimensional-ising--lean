module

public import UniqueCFT.Selection.PotentialDensity
public import UniqueCFT.Selection.PotentialAngleLaw
public import UniqueCFT.Geometry.RepairObservation

/-! The physical endpoint law samples a scale in a compact log-time
interval, two independently bounded log-radius coordinates, and a
bounded cutoff. All four observables can therefore be used at fixed
mesh without imposing any bound across mesh sizes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Real MeasureTheory Filter Set UniqueCFT.Geometry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b B C : ℝ}
  {φ f : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {θ : Ω → ℝ}

theorem testedRadii.label_support (a b : ℝ) (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) :
    ∀ᵐ z ∂testedRadii a b φ χ t, z.1.1 ∈ Ioo a b ∧ z.1.2 ∈ Ioo a b := by
  have ha : testedRadii a b φ χ t ≪ radiusLaw a b := withDensity_absolutelyContinuous _ _
  exact ha.ae_le (Measure.quasiMeasurePreserving_fst.ae (labelSquare.interior a b))

theorem PhysicalDensity.mesh (h : PhysicalDensity φ χ a b B)
    (g : AngleWindow μ θ f C) (t η : ℝ) :
    let ν := physicalLaw a b φ χ t μ
    Observed ν (fun z => exp z.1.2) ∧ Observed ν (fun z => exp z.1.1.1) ∧
    Observed ν (fun z => exp z.1.1.2) ∧ Observed ν (fun z => η * θ z.2) := by
  have := h.radii_probability t
  have hl := testedRadii.label_support a b φ χ t
  refine ⟨⟨measurable_exp.comp measurable_fst.snd, exp (t+1), ?_⟩,
    ⟨measurable_exp.comp measurable_fst.fst.fst, exp b, ?_⟩,
    ⟨measurable_exp.comp measurable_fst.fst.snd, exp b, ?_⟩,
    (Observed.const _ η).mul ⟨g.sample.comp measurable_snd, 1 / 3, ?_⟩⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.support t)] with z hz
    have hs : |z.1.2 - t| < 1 := lt_of_not_ge fun h' => hz.2 (h.time.zero _ h').1
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by linarith [(abs_lt.mp hs).2])
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl] with z hz
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hz.1.2.le
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl] with z hz
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hz.2.2.le
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae g.band] with z hz
  rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ θ z.2)]
  exact hz.2

end UniqueCFT.Selection
end
