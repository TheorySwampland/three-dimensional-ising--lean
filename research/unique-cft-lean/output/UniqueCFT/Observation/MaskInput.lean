module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Switching between a noisy signal and a second noise observation in
the finite observation subspace. The two input arrays are represented
by L² functions. No point values of continuum white noise are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Selection on a measurable region as an operation on L² classes.
The extension by zero outside the measurable regions plays no role. -/
def switchInput (S : Set X) (Y W : Lp ℝ 2 μ) : Lp ℝ 2 μ := by
  classical
  exact if h : MeasurableSet S then
    (MemLp.piecewise h.nullMeasurableSet ((Lp.memLp Y).restrict S)
      ((Lp.memLp W).restrict Sᶜ)).toLp _ else 0

theorem switchInput_apply {S : Set X} (hS : MeasurableSet S) (Y W : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (x ∈ S → switchInput S Y W x = Y x) ∧ (x ∉ S → switchInput S Y W x = W x) := by
  classical
  rw [switchInput, dite_eq_left hS]
  filter_upwards [(MemLp.piecewise hS.nullMeasurableSet ((Lp.memLp Y).restrict S)
    ((Lp.memLp W).restrict Sᶜ)).coeFn_toLp] with x hx
  by_cases h : x ∈ S <;> simp [hx, Set.piecewise, h]

@[simp] theorem switchInput_empty (Y W : Lp ℝ 2 μ) : switchInput ∅ Y W = W := by
  apply Lp.ext
  filter_upwards [switchInput_apply MeasurableSet.empty Y W] with x hx
  exact hx.2 (Set.notMem_empty _)

@[simp] theorem switchInput_univ (Y W : Lp ℝ 2 μ) : switchInput Set.univ Y W = Y := by
  apply Lp.ext
  filter_upwards [switchInput_apply MeasurableSet.univ Y W] with x hx
  exact hx.1 (Set.mem_univ _)

/-- Simultaneous sign flip acts on the whole masked observation. -/
theorem switchInput_neg {S : Set X} (hS : MeasurableSet S) (Y W : Lp ℝ 2 μ) :
    switchInput S (-Y) (-W) = -switchInput S Y W := by
  apply Lp.ext
  filter_upwards [switchInput_apply hS (-Y) (-W), switchInput_apply hS Y W,
    Lp.coeFn_neg Y, Lp.coeFn_neg W, Lp.coeFn_neg (switchInput S Y W)] with x h₁ h₂ hy hw ht
  by_cases h : x ∈ S
  · rw [h₁.1 h, hy, ht, Pi.neg_apply, Pi.neg_apply, h₂.1 h]
  · rw [h₁.2 h, hw, ht, Pi.neg_apply, Pi.neg_apply, h₂.2 h]

/-- Simultaneous pullback of both data arrays and the mask. The equality
of mask bits need only hold almost everywhere. -/
theorem switchInput_comp {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : X → X} (hf : MeasurePreserving f μ μ) (h : ∀ᵐ x ∂μ, f x ∈ S ↔ x ∈ T)
    (Y W : Lp ℝ 2 μ) :
    switchInput T (Lp.compMeasurePreserving f hf Y) (Lp.compMeasurePreserving f hf W) =
      Lp.compMeasurePreserving f hf (switchInput S Y W) := by
  apply Lp.ext
  filter_upwards [switchInput_apply hT (Lp.compMeasurePreserving f hf Y)
      (Lp.compMeasurePreserving f hf W),
    hf.quasiMeasurePreserving.ae (switchInput_apply hS Y W),
    Lp.coeFn_compMeasurePreserving Y hf, Lp.coeFn_compMeasurePreserving W hf,
    Lp.coeFn_compMeasurePreserving (switchInput S Y W) hf, h] with x h₁ h₂ hy hw ht he
  by_cases hx : x ∈ T
  · rw [h₁.1 hx, hy, ht, Function.comp_apply, Function.comp_apply, h₂.1 (he.mpr hx)]
  · rw [h₁.2 hx, hw, ht, Function.comp_apply, Function.comp_apply, h₂.2 (mt he.mp hx)]


end UniqueCFT.Observation
end
