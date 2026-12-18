module

public import StressTensor.Affine.Collision.Channel
public import UniqueCFT.Observation.Overlap.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cell sums for a finite grid and all its ordered powers. The same
calculation also realizes each restricted magnetic overlap by an
auxiliary diagonal Gaussian observation on the original grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory
open scoped RealInnerProductSpace

variable {D : Finset Site} {s : ℕ} {ν : CriticalState}

/-- Rounding with values in the finite signal domain. -/
def index (D : Finset Site) (s : ℕ) (x : Spread.Space D s) : ↥D :=
  ⟨Spread.site D s x, Spread.site_mem x⟩

theorem measurable_index (D : Finset Site) (s : ℕ) : Measurable (index D s) :=
  (Spread.measurable_site D s).subtype_mk

theorem cell_index (μ : Measure (Spread.Space D s)) (i : ↥D) :
    cellWeight μ (index D s) i = cellWeight μ (Spread.site D s) i.val := by
  unfold cellWeight
  congr 1
  exact Set.ext fun _ => Subtype.ext_iff

theorem sum_cells {X I : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure X) [IsFiniteMeasure μ]
    {r : X → I} (hr : Measurable r) (f : I → ℝ) :
    (∫ x, f (r x) ∂μ) = ∑ i, cellWeight μ r i * f i := by
  have hi : Integrable f (μ.map r) := Integrable.of_finite
  rw [← integral_map hr.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hr (measurableSet_singleton _)]
  rfl

theorem sum_locations (μ : Measure (Spread.Space D s)) [IsFiniteMeasure μ]
    (n : ℕ) (f : (Fin n → ↥D) → ℝ) :
    (∫ x, f (index D s ∘ x) ∂locations μ n) =
      ∑ t, (∏ i, cellWeight μ (Spread.site D s) (t i).val) * f t := by
  have hm : Measurable (fun x : Fin n → Spread.Space D s => index D s ∘ x) :=
    Measurable.of_eval fun i => (measurable_index D s).comp (measurable_pi_apply i)
  rw [sum_cells _ hm f]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : {x : Fin n → Spread.Space D s | index D s ∘ x = t} =
      Set.univ.pi (fun i => {z | Spread.site D s z = (t i).val}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h i => congrArg Subtype.val (congrFun h i), fun h => funext fun i => Subtype.ext (h i)⟩
  simp only [cellWeight, measureReal_def, locations, he, Measure.pi_pi, ENNReal.toReal_prod]

/-- Strength of one auxiliary Gaussian coordinate. -/
def extra (ν : CriticalState) (μ : Measure (Spread.Space D s)) (a : ℝ) (i : Site) : ℝ :=
  Real.sqrt (a * cellWeight μ (Spread.site D s) i * unit ν s ^ 2)

theorem extra_sq (ν : CriticalState) (μ : Measure (Spread.Space D s)) {a : ℝ}
    (ha : 0 ≤ a) (i : Site) :
    extra ν μ a i ^ 2 = a * cellWeight μ (Spread.site D s) i * unit ν s ^ 2 :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg ha (cellWeight_nonneg _ _ _)) (sq_nonneg _))

theorem signal_apply (D : Finset Site) (b : Site → ℝ) (ω : State D) (i : ↥D) :
    signal D b ω i = b i.val * spinValue (read D ω) i.val := rfl

theorem overlap_inner (ν : CriticalState) (μ : Measure (Spread.Space D s)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 ≤ a) (ω τ : State D) :
    ⟪signal D (extra ν μ a) ω, signal D (extra ν μ a) τ⟫ =
      a * windowProduct μ (field ν D s (Spread.site D s)) ω τ := by
  let f (i : ↥D) := unit ν s * spinValue (read D ω) i.val * (unit ν s * spinValue (read D τ) i.val)
  change _ = a * ∫ x, f (index D s x) ∂μ
  rw [PiLp.inner_apply, sum_cells _ (measurable_index D s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, signal_apply, signal_apply, cell_index]
  unfold f
  rw [mul_mul_mul_comm, ← sq, extra_sq ν μ ha]
  ring

theorem field_integrable (ν : CriticalState) (μ : Measure (Spread.Space D s))
    [IsFiniteMeasure μ] (ω τ : State D) :
    Integrable (fun x => field ν D s (Spread.site D s) ω x *
      field ν D s (Spread.site D s) τ x) μ := by
  let f (i : ↥D) := unit ν s * spinValue (read D ω) i.val * (unit ν s * spinValue (read D τ) i.val)
  have hi : Integrable f (μ.map (index D s)) := Integrable.of_finite
  exact hi.comp_measurable (measurable_index D s)

end StressTensor.Affine.Collision
end
