module

public import StressTensor.Affine.Translation.Displacement
public import StressTensor.Affine.Translation.Shift
public import StressTensor.Affine.Partition.Velocity
import UniqueCFT.Observation.PriorityBound
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Centering and each independent priority average cost at most two
in the first absolute moment. No cardinality of a set of masks enters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Finset UniqueCFT.Observation
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)
open Exchange

variable {ν : CriticalState} {D : Finset Site} {C : ℝ}

theorem size_centered (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (S : Finset ↥D) (u : Speed) :
    size ν (centered ν D b S u) ≤ 2 * size ν (meanScore ν D b u 0 S) := by
  let f := meanScore ν D b u 0 S
  have hi := (meanScore_local ν D b u 0 S).integrable ν.val
  have hj : Integrable (fun σ => |f σ| + |∫ τ, f τ ∂ν.val.toMeasure|) ν.val.toMeasure :=
    hi.abs.add (integrable_const _)
  refine (integral_mono ((centered_local ν D b S u).integrable ν.val).abs hj
    (fun σ => abs_sub _ _)).trans ?_
  rw [integral_add hi.abs (integrable_const _), integral_const, probReal_univ, one_smul, two_mul]
  exact add_le_add le_rfl (abs_integral_le_integral_abs)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem size_average {L : Finset ι → Reading} (i : ι)
    (hl : ∀ P, SpinLocal D (L P)) (h : ∀ P, size ν (L P) ≤ C) :
    size ν (averageIncrement L i) ≤ 2 * C := by
  let : Nonempty (Priority ι) := ⟨Fintype.equivFin ι⟩
  let F := fun π : Priority ι => cellIncrement L i (π.predecessors i)
  have hi (P) := (hl P).integrable ν.val
  have hj (π) : Integrable (fun σ => |F π σ|) ν.val.toMeasure :=
    ((hi _).sub (hi _)).abs
  have hk : Integrable (fun σ => Finset.expect Finset.univ (fun π => |F π σ|)) ν.val.toMeasure := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun π _ => hj π).div_const _
  refine (integral_mono ((average_local D hl i).integrable ν.val).abs hk
    (fun σ => by rw [averageIncrement_apply]; exact Finset.abs_expect_le _ _)).trans ?_
  rw [integral_finite_average hj]
  refine Finset.expect_le Finset.univ_nonempty fun π _ => ?_
  let P := π.predecessors i
  refine (integral_mono (hj π) ((hi (insert i P)).abs.add (hi P).abs)
    (fun σ => abs_sub _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi _).abs (hi _).abs, two_mul]
  exact add_le_add (h _) (h _)

theorem size_double {L : Finset ι → Finset κ → Operator} (i : ι) (j : κ) (u : Speed)
    (hl : ∀ P Q, SpinLocal D (L P Q u)) (h : ∀ P Q, size ν (L P Q u) ≤ C) :
    size ν (Local.doubleIncrement L i j u) ≤ 2 * (2 * C) := by
  rw [Local.double_apply, Local.doubleIncrement]
  exact size_average i (fun P => average_local D (hl P) j)
    (fun P => size_average j (hl P) (h P))

theorem size_constant {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    {u : Point 2} (hu : ∀ d, |u d / t| ≤ a)
    (L : Operator) (hl : ∀ v, SpinLocal D (L v))
    (h : ∀ d, size ν (L (translation t d)) ≤ C) :
    size ν (L (fun _ => u)) ≤ 3*a*C := by
  have he : (fun _ : Site => u) = ∑ d : Fin 3, (u d/t) • translation t d := by
    funext i j
    simp [Finset.sum_apply, translation, Pi.single_apply, mul_ite,
      div_mul_cancel₀ _ ht.ne']
  rw [he, map_sum]
  have hi (d) := (hl ((u d/t) • translation t d)).integrable ν.val
  have hj := integrable_finsetSum Finset.univ fun d _ => hi d
  have hk := integrable_finsetSum Finset.univ fun d _ => (hi d).abs
  unfold size
  simp only [Finset.sum_apply]
  refine (integral_mono hj.abs hk (fun σ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [integral_finsetSum _ (fun d _ => (hi d).abs)]
  calc
    _ ≤ ∑ _ : Fin 3, a*C := by
      refine Finset.sum_le_sum fun d _ => ?_
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul]
      exact mul_le_mul (hu d) (h d) (UniqueCFT.Report.Response.size_nonneg _ _) ha
    _ = _ := by simp [mul_assoc]

end StressTensor.Affine.Translation
end
