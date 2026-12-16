module

public import UniqueCFT.Entropy.Loop.Polar
public import UniqueCFT.Entropy.Loop.Increment

/-! Change the order of entry time and radius in the exact lattice
increment. At each time the slice is the moving semicircle in radial
coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real MeasureTheory Set Filter

def slice (S : Finset Site → ℝ) (d r θ : ℝ) : ℝ :=
  ∫ ρ in radial d r, ρ * pressure S d r (tracePoint d r θ ρ)

variable {d r a b M : ℝ} {S : Finset Site → ℝ}

theorem Gap.joint (h : Gap d r) (hm : SiteBound S M) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.2 * pressure S d r (tracePoint d r p.1 p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (radial d r))) := by
  have : IsFiniteMeasure (volume.restrict (radial d r)) := by unfold radial; infer_instance
  have hf : Measurable (fun p : ℝ × ℝ => p.2 * pressure S d r (tracePoint d r p.1 p.2)) :=
    measurable_snd.mul ((measurable_pressure S d r).comp (measurable_tracePoint d r))
  apply Integrable.of_bound hf.aestronglyMeasurable ((d + r) * M)
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod (volume.restrict (radial d r)),
      p.2 ∈ radial d r := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hp] with p hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.radius hz)]
  exact mul_le_mul hz.2.le (pressure_bound hm _ _ _) (abs_nonneg _) ((h.radius hz).le.trans hz.2.le)

theorem Gap.slice_integrable (h : Gap d r) (hm : SiteBound S M) (a b : ℝ) :
    IntervalIntegrable (slice S d r) volume a b :=
  ⟨(h.joint hm a b).integral_prod_left, (h.joint hm b a).integral_prod_left⟩

/-- The entropy is a primitive of the radial slice. This statement
holds on every subinterval of the first quarter-turn. -/
theorem Gap.slice_increment (h : Gap d r) (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2)) (hab : a ≤ b) :
    entropy S d r b - entropy S d r a = ∫ θ in a..b, slice S d r θ := by
  rw [h.increment hs ht hm ha hb hab,
    h.polar ha hb hab (measurable_pressure S d r) (pressure_bound hm d r)]
  simp only [slice, intervalIntegral.integral_of_le hab]
  exact (integral_integral_swap
    (f := fun θ ρ => ρ * pressure S d r (tracePoint d r θ ρ)) (h.joint hm a b)).symm

end UniqueCFT.Entropy.Sweep.ArcLoop
end
