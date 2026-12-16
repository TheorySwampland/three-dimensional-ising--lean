module

public import UniqueCFT.Lattice.Inner.Polygon.Derivative
public import UniqueCFT.Entropy.Inner.Polygon.Quotient
public import UniqueCFT.Selection.PotentialSlice
public import UniqueCFT.Selection.Loop.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform averaging in the polygon radius label. All label
measurability assertions include the physical logarithmic time shift
as a possible independent variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

namespace PolygonLabel

/-- Fixed lower and upper averaging labels. -/
def lo : ℝ := 1/16
def hi : ℝ := 1/12

theorem ordered : lo < hi := by norm_num [lo,hi]

theorem width : hi - lo = 1/48 := by norm_num [lo,hi]

/-- A probability sampling the entire fixed label interval. -/
def uniform : PolygonLabels where
  law := ⟨uniformLabel lo hi, uniformLabel.probability ordered⟩
  support := uniformLabel.support _ _

variable {n : ℕ} {v r x : ℝ}

theorem label_radius (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) (hx : x ∈ Icc lo hi) : r ≤ radius n v x r :=
  (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 8)).trans (radius_lower hn hv hl hx hr)

/-- The scaled horizontal derivative with its strip rate subtracted. -/
def charge (ν : CriticalState) (n : ℕ) (v r x : ℝ) :=
  r * (sideDerivative (planeEntropy ν) n (radius n v x r) r +
    stripGap (planeEntropy ν) (2 * radius n v x r))

theorem charge_nonneg (ν : CriticalState) (hn : 256 ≤ n) (hv : 0 < v)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hr : 0 < r) (hx : x ∈ Icc lo hi) :
    0 ≤ charge ν n v r x :=
  mul_nonneg hr.le (sideDerivative_add_gap_nonneg (planeStripEntropy ν) (by omega)
    hr (label_radius hn hv hl hr hx))

theorem charge_measurable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (ν : CriticalState)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    {R Y : X → ℝ} (hr : Continuous R) (hx : Continuous Y)
    (ha : ∀ᵐ z ∂μ, 0 < R z ∧ Y z ∈ Icc lo hi) :
    AEMeasurable (fun z => charge ν n v (R z) (Y z)) μ := by
  let Q := fun z => radius n v (Y z) (R z)
  have hq : Continuous Q := continuous_radius n v hx hr
  have h := planeStripEntropy ν
  have he := ha.mono fun _ hz => And.intro hz.1 (label_radius hn hv hl hz.1 hz.2)
  have hm := aemeasurable_initial h (by omega : 2 ≤ n) hq hr he
  have hg : AEMeasurable (fun z => stripGap (planeEntropy ν) (2 * Q z)) μ := by
    have hb : Measurable (fun z => pairLog (planeEntropy ν) (log (Q z)) / Q z) :=
      ((pair_continuous h).measurable.comp (measurable_log.comp hq.measurable)).div hq.measurable
    refine hb.aemeasurable.congr ?_
    filter_upwards [he] with z hz
    have hp : 0 < Q z := hz.1.trans_le hz.2
    rw [pairLog,exp_log hp,mul_div_cancel_left₀ _ hp.ne']
  exact hr.measurable.aemeasurable.mul ((hm.sub aemeasurable_const).add hg)

theorem sample_measurable (ν : CriticalState) (hn : 256 ≤ n)
    (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    AEMeasurable (sampledDerivative ν n v t)
      ((timeMeasure α).prod uniform.law.toMeasure) := by
  have : IsProbabilityMeasure (timeMeasure α) := timeMeasure.probability hα
  refine charge_measurable ν hn hv hl
    (R := fun z : ℝ × ℝ => exp (t+z.1)) (Y := Prod.snd)
    (continuous_exp.comp (continuous_const.add continuous_fst)) continuous_snd ?_
  exact (Measure.quasiMeasurePreserving_snd.ae uniform.support).mono
    fun _ hz => ⟨exp_pos _,hz⟩

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
