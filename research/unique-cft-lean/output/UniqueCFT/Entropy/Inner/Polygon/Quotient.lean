module

public import UniqueCFT.Entropy.Inner.Polygon.Measurable
public import UniqueCFT.Entropy.Inner.Polygon.Label
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Measurability of the initial horizontal derivative, via finite
elongations on the same sample. The admissible radius conditions are
needed only almost everywhere in the joint parameter law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {S : Finset Site → ℝ} {M : ℝ}

theorem measurable_family (S : Finset Site → ℝ) {A : X → Set ℂ}
    (hw : ∀ x, Window (A x)) (ha : MeasurableSet {p : X × ℂ | p.2 ∈ A p.1}) :
    Measurable (fun x => average S (A x)) := by
  have hm : Measurable (fun p : X × (Circle × ℂ) => S (sites p.2 (A p.1))) := by
    change Measurable (S ∘ fun p : X × (Circle × ℂ) => sites p.2 (A p.1))
    refine (measurable_of_countable S).comp ?_
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_sites (hw _).bounded]
    exact measurableSet_setOfPred.mp
      ((measurable_fst.prodMk ((measurable_position i).comp measurable_snd)) ha)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

variable [TopologicalSpace X] [OpensMeasurableSpace X]
    {L Q R : X → ℝ}

theorem measurable_elongated (S : Finset Site → ℝ) (hn : 0 < n)
    (hl : Continuous L) (hr : Continuous R) (s : ℝ) :
    Measurable (fun x => elongated S (rounded n (L x) (R x)) s) :=
  measurable_family S (A := fun x => extend (rounded n (L x) (R x)) 0 s)
    (fun _ => window_extend (window_rounded _ _ _) (open_rounded _ _ _) _ _)
    (measurable_reach_on (Icc 0 s) hn (hl.comp continuous_fst)
      (hr.comp continuous_fst) continuous_snd)

theorem measurable_polygonCost (S : Finset Site → ℝ) (hn : 0 < n)
    (hq : Continuous Q) (hr : Continuous R) :
    Measurable (fun x => polygonCost S n (Q x) (R x)) := by
  have he := measurable_elongated S hn (continuous_side n hq hr) hr 0
  simp only [elongated_zero] at he
  exact he.sub ((((continuous_side n hq hr).measurable.const_mul _).add
    (hr.measurable.const_mul _)).mul_const _)

theorem aemeasurable_initial (h : StripEntropy S M) (hn : 2 ≤ n) {μ : Measure X}
    (hq : Continuous Q) (hr : Continuous R)
    (ha : ∀ᵐ x ∂μ, 0 < R x ∧ R x ≤ Q x) :
    AEMeasurable (fun x => initialSlope S (rounded n (side n (Q x) (R x)) (R x))) μ := by
  let F := fun x => elongated S (rounded n (side n (Q x) (R x)) (R x))
  let d := fun k : ℕ => 1 / (k+1 : ℝ)
  have hd : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun _ => one_div_pos.mpr (by positivity)⟩
  have he (s : ℝ) : Measurable (fun x => F x s) :=
    measurable_elongated S (by omega : 0 < n) (continuous_side n hq hr) hr s
  have hm (k : ℕ) : Measurable (fun x => slope (F x) 0 (d k)) := by
    simp only [slope_def_field, sub_zero]
    exact ((he _).sub (he _)).div_const _
  refine aemeasurable_of_tendsto_metrizable_ae' (fun k => (hm k).aemeasurable) ?_
  filter_upwards [ha] with x hx
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp (rounded_deriv h hn hx.1 hx.2)
  rw [Ici_sdiff_left] at ht
  exact ht.comp hd

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
