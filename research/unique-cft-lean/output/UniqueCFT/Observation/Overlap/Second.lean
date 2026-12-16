module

public import UniqueCFT.Observation.Overlap.Moment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! One overlap is allowed to have only a small second moment. The other
factors are paid for by the individual exponential bounds, with the order
doubled. This gives a uniform estimate for a thin boundary layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {o : Fin m → Ω → ℝ} {c : Fin m → ℝ} {K : ℝ}

/-- Cost of integrating twice the list of ordinary labels. -/
def squareCost (K : ℝ) (c : Fin m → ℝ) : ℝ :=
  2 * K * ((m + m).factorial : ℝ) * (∏ i, (c i)⁻¹) ^ 2

/-- Appending a copy of each window does not require any new moment
input. The two copies use the same random argument. -/
theorem abs_product_square (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (ho : ∀ i, Measurable (o i))
    (hpos : ∀ i, Integrable (fun ω => Real.exp (c i * o i ω)) μ ∧
      (∫ ω, Real.exp (c i * o i ω) ∂μ) ≤ K)
    (hneg : ∀ i, Integrable (fun ω => Real.exp (-(c i * o i ω))) μ ∧
      (∫ ω, Real.exp (-(c i * o i ω)) ∂μ) ≤ K) :
    Integrable (fun ω => (∏ i, |o i ω|) ^ 2) μ ∧
      (∫ ω, (∏ i, |o i ω|) ^ 2 ∂μ) ≤ squareCost K c := by
  let d : Fin (m + m) → Fin m := Fin.append id id
  have h := abs_product_expectation (c := fun i => c (d i)) (o := fun i => o (d i))
    (fun i => hc (d i)) hK (fun i => ho (d i))
    (fun i => hpos (d i)) (fun i => hneg (d i))
  simpa only [Fin.prod_univ_add (a := m) (b := m), d, Fin.append_left,
    Fin.append_right, id_eq, squareCost, sq] using h

/-- Cauchy–Schwarz with one distinguished overlap u, which may vary
with the thickness of the boundary layer. -/
theorem abs_product_with_one {u : Ω → ℝ} (hu : MemLp u 2 μ)
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K) (ho : ∀ i, Measurable (o i))
    (hpos : ∀ i, Integrable (fun ω => Real.exp (c i * o i ω)) μ ∧
      (∫ ω, Real.exp (c i * o i ω) ∂μ) ≤ K)
    (hneg : ∀ i, Integrable (fun ω => Real.exp (-(c i * o i ω))) μ ∧
      (∫ ω, Real.exp (-(c i * o i ω)) ∂μ) ≤ K) :
    Integrable (fun ω => |u ω| * ∏ i, |o i ω|) μ ∧
      (∫ ω, |u ω| * ∏ i, |o i ω| ∂μ) ≤
        Real.sqrt (∫ ω, u ω ^ 2 ∂μ) * Real.sqrt (squareCost K c) := by
  let v (ω : Ω) := ∏ i, |o i ω|
  obtain ⟨hi, hb⟩ := abs_product_square hc hK ho hpos hneg
  have mv : Measurable v := by unfold v; fun_prop
  have hv := (memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mpr hi
  have hv' : MemLp v 2 μ := hv
  refine ⟨hu.abs.integrable_mul hv', ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr (by norm_num) : Real.HolderConjugate 2 2)
    (f := fun ω => |u ω|) (g := v)
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall (fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _))
    (μ := μ) (by norm_num; exact hu.abs) (by norm_num; exact hv')
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))

end UniqueCFT.Overlap
end
