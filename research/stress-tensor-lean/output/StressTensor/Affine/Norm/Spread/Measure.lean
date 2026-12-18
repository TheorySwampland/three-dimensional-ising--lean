module

public import StressTensor.Affine.Norm.Spread.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Piecewise constant signal mass on the scattered lattice. In the
original spin units the density on a cell is exactly 64 times its
variance-normalized detector weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Lattice.Collision (unit)
open UniqueCFT.Overlap (varianceScale varianceScale_pos axial_pos)

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (s : ℕ) (o : Site) (l : ℝ)

def weight (i : Site) : ℝ :=
  if (latticeRadius (i-o) : ℝ) ≤ l*s then 64 * varianceScale ν s * b i ^ 2 else 0

def scatter : Measure (Space D s) :=
  (base D s).withDensity fun x => ENNReal.ofReal (weight ν b s o l (site D s x))

theorem fiber (i : Site) :
    scatter ν D b s o l {x | site D s x = i} =
      ENNReal.ofReal (weight ν b s o l i) * base D s {x | site D s x = i} := by
  have hm : MeasurableSet {x | site D s x = i} :=
    (measurable_site D s) (measurableSet_singleton i)
  rw [scatter, withDensity_apply _ hm, ← setLIntegral_const]
  exact setLIntegral_congr_fun hm fun x (hx : site D s x = i) => by rw [hx]

theorem mass (hs : 0 < s) (i : Site) :
    (scatter ν D b s o l).real {x | site D s x = i} =
      if i ∈ D ∧ (latticeRadius (i-o) : ℝ) ≤ l*s then (b i / unit ν s)^2 else 0 := by
  rw [Measure.real, fiber, ENNReal.toReal_mul]
  by_cases hi : i ∈ D
  · rw [base_fiber hi, scale_eq hs]
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hv := varianceScale_pos ν hs'
    have hq := axial_pos ν s
    by_cases h : (latticeRadius (i-o) : ℝ) ≤ l*s
    · rw [ite_eq_left ⟨hi, h⟩, weight, ite_eq_left h, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), unit, div_inv_eq_mul, mul_pow (b i), Real.sq_sqrt hq.le,
        varianceScale]
      field_simp
      ring
    · simp [weight, h]
  · have he : {x | site D s x = i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x (hx : site D s x = i) => hi (hx ▸ site_mem x)
    simp [he, hi]

theorem scatter_le {dmax : ℝ} (hd : 0 < dmax) (hs : 0 < s)
    (hb : ∀ i, b i ^ 2 ≤ dmax / varianceScale ν s)
    {T : Set (Space D s)} (hT : MeasurableSet T) {c : Point 2} {r : ℝ} (hr : 0 < r)
    (ht : ∀ x ∈ T, (latticeRadius (site D s x - o) : ℝ) ≤ l*s →
      x.val ∈ Metric.closedBall c r) :
    scatter ν D b s o l T ≤ ENNReal.ofReal (64*dmax * (2*r)^3) := by
  let U : Set (Space D s) := Subtype.val ⁻¹' Metric.closedBall c r
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet.preimage measurable_subtypeVal
  let f := U.indicator (fun _ => ENNReal.ofReal (64*dmax))
  have hv := varianceScale_pos ν (show 0 < (s : ℝ) by exact_mod_cast hs)
  rw [scatter, withDensity_apply _ hT]
  refine le_trans (setLIntegral_mono' (g := f) hT ?_) ?_
  · intro x hx
    by_cases h : (latticeRadius (site D s x - o) : ℝ) ≤ l*s
    · have hx' : x ∈ U := ht x hx h
      unfold f
      rw [weight, ite_eq_left h, Set.indicator_of_mem hx']
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hv).mp (hb _)) (by norm_num)
    · rw [weight, ite_eq_right h, ENNReal.ofReal_zero]
      exact bot_le
  · refine (setLIntegral_le_lintegral _ f).trans ?_
    unfold f
    rw [lintegral_indicator hU, setLIntegral_const, base_apply,
      ENNReal.ofReal_mul (show 0 ≤ 64*dmax by positivity)]
    refine mul_le_mul_right ?_ _
    have hm : Subtype.val '' U ⊆ Metric.closedBall c r := Set.image_preimage_subset _ _
    refine (measure_mono hm).trans_eq ?_
    rw [Real.volume_pi_closedBall _ hr.le, Fintype.card_fin]

end StressTensor.Affine.Spread
end
