module

public import UniqueCFT.Lattice.ExternalField.Partition
public import UniqueCFT.Lattice.ExternalField.BandMeasurable
public import UniqueCFT.Lattice.Observation.ArrayLaw

/-! Screening a Gaussian log likelihood increment by the log odds
of a separating Ising band. The ambient and restricted sensors may
live in different Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI.Harnack Overlap Mixing
open scoped RealInnerProductSpace Classical

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D I : Finset Site} {v : ↥D → E} {w : ↥D → F}

/-- At fixed model and fixed volume the Gaussian energy and the
zero-field normalizer both cancel from a log increment. -/
theorem log_density_change (hv : Signal.Orthogonal v) (x y : E) :
    Real.log (Mixture.density (gridPrior D) (inputSignal v) y) -
      Real.log (Mixture.density (gridPrior D) (inputSignal v) x) =
    Real.log (part (coupling (graph D)) (field id v y)) -
      Real.log (part (coupling (graph D)) (field id v x)) := by
  have hc := mul_pos (part_pos (coupling (graph D)) 0)
    (Real.exp_pos ((∑ i, ‖v i‖ ^ 2) / 2))
  rw [gridPrior, inputSignal, density_eq _ _ _ hv, density_eq _ _ _ hv,
    zero_add, zero_add, Real.log_div (part_pos _ _).ne' hc.ne',
    Real.log_div (part_pos _ _).ne' hc.ne', sub_sub_sub_cancel_right]

/-- The restricted model keeps the fields of every site within the
outer surface. The field increments agree everywhere and vanish
outside the inner surface. No independence of the two records is needed. -/
theorem abs_log_change_le_bandCost (o : Site) {r R : ℕ} (hr : r < R)
    (hv : Signal.Orthogonal v) (hw : Signal.Orthogonal w) (x y : E) (a b : F)
    (hi : ∀ i, r < latticeRadius (i.val - o) → ⟪v i, y⟫ = ⟪v i, x⟫)
    (ho : ∀ i, latticeRadius (i.val - o) < R → ⟪w i, a⟫ = ⟪v i, x⟫)
    (he : ∀ i, ⟪w i, b⟫ - ⟪w i, a⟫ = ⟪v i, y⟫ - ⟪v i, x⟫) :
    |(Real.log (Mixture.density (gridPrior D) (inputSignal v) y) -
      Real.log (Mixture.density (gridPrior D) (inputSignal v) x)) -
     (Real.log (Mixture.density (gridPrior D) (inputSignal w) b) -
      Real.log (Mixture.density (gridPrior D) (inputSignal w) a))| ≤
      bandCost D o r R (field id v x) := by
  rw [log_density_change hv, log_density_change hw]
  have heq : field id v y + (field id w a - field id v x) = field id w b := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, field_id]
    linarith only [he i]
  have h := abs_log_part_le_bandCost o hr (field id v x) (field id v y - field id v x)
    (field id w a - field id v x)
    (fun i h => sub_eq_zero.mpr (by simpa only [field_id] using hi i h))
    (fun i h => sub_eq_zero.mpr (by simpa only [field_id] using ho i h))
  simpa only [add_sub_cancel, heq] using h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ↥I → E}

/-- Apply the mean band budget under an arbitrary coupling of the
incoming report with the other three records. -/
theorem integral_abs_le_bandCost (o : Site) {r R : ℕ} (hr : r < R)
    {x : X → E} (hx : MeasurePreserving x μ (inputLaw u))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ z ∂μ, |f z| ≤ bandCost D o r R (field id v (x z))) :
    Integrable f μ ∧
    (∫ z, |f z| ∂μ) ≤ ∫ g, bandCost D o r R g ∂arrayFieldLaw v u := by
  have hp : MeasurePreserving (field id v ∘ x) μ (arrayFieldLaw v u) :=
    (show MeasurePreserving (field id v) (inputLaw u) (arrayFieldLaw v u) from
      ⟨Measurable.of_eval (measurable_field_id v), rfl⟩).comp hx
  have hb := integrable_bandCost o hr (arrayFieldLaw v u)
  have hc := hp.integrable_comp_of_integrable hb
  have hi : Integrable f μ := hc.mono' hf (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hle)
  have hm := hb.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  have he := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at he
  exact ⟨hi, (integral_mono_ae hi.abs hc hle).trans_eq he.symm⟩

end UniqueCFT.Observation.Gibbs
end
