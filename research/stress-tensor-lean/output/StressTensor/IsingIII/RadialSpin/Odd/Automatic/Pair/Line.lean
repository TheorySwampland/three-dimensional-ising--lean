module

public import StressTensor.Separation.Level
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A radial matrix coefficient along a segment can be recovered from
the coefficient of one derivative. At equal energies it is constant,
and a unit energy gap gives a linear form on the insertion point. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter Set QFTInfra.Foundation UniqueCFT.Radial StressTensor.Unitarity StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ}

theorem pair_segment (hv : Mode hcf.1 d v) {x : Point 2} (hx : radius x < 1)
    {P : ℝ → ℝ} (hp : ∀ t : ℝ, radius (t • x) < 1 →
      HasDerivAt P ⟪u, fieldAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d x v) (t • x)⟫ t) :
    ⟪u, fieldAt hμ hcf.1 d v x⟫ - P 1 = ⟪u, v⟫ - P 0 := by
  let f := fun s : ℝ => ⟪u, fieldAt hμ hcf.1 d v (s • x)⟫ - P s
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hr : radius (t • x) < 1 := by
      rcases ht.1.eq_or_lt with he | he
      · simp [← he, radius_is_norm]
      rw [radius_scale he]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans_lt hx
    have hd := (fieldAt_derivative hμ hcf hv hr x).scomp_of_eq t
      ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    rw [one_smul] at hd
    have hd' := ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hd).fun_sub (hp t hr)
    simp only [Function.comp_apply, innerSL_apply_apply, sub_self] at hd'
    exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [f, sub_smul, add_sub_cancel])
  have hc : ContinuousOn f (Icc 0 1) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have h := constant_of_has_deriv_right_zero hc
    (fun t ht => (hz t (mem_Icc_of_Ico ht)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [f, one_smul, zero_smul, fieldAt_zero] using h

theorem equal_pair (hu : Mode hcf.1 d u) (hv : Mode hcf.1 d v)
    {x : Point 2} (hx : radius x < 1) :
    ⟪u, fieldAt hμ hcf.1 d v x⟫ = ⟪u, v⟫ := by
  rw [← sub_zero ⟪u, fieldAt hμ hcf.1 d v x⟫, ← sub_zero ⟪u, v⟫]
  refine pair_segment hμ hcf hv hx (P := fun _ => 0) ?_
  intro t ht
  rw [mode_high hμ hcf hu (descendant_mode hμ hcf hv x) ht (lt_add_one d)]
  exact hasDerivAt_const _ _

theorem linear_value (hu : Mode hcf.1 3 u) (hv : Mode hcf.1 2 v)
    {x : Point 2} (hx : radius x < 1) :
    ⟪u, fieldAt hμ hcf.1 2 v x⟫ = ⟪u, descendant hμ hcf.1 2 x v⟫ := by
  have he := pair_segment hμ hcf hv hx (u := u)
    (P := fun t => t * ⟪u, descendant hμ hcf.1 2 x v⟫) (by
      intro t ht
      have hu' : Mode hcf.1 (2+1) u := by norm_num; exact hu
      rw [equal_pair hμ hcf hu' (descendant_mode hμ hcf hv x) ht]
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪u, descendant hμ hcf.1 2 x v⟫)
  rw [mode_orthogonal hμ hcf hu hv (by norm_num), zero_mul, sub_self, one_mul] at he
  exact sub_eq_zero.mp he

theorem linear_pair (hu : Mode hcf.1 3 u) (hv : Mode hcf.1 2 v) :
    ∃ L : Point 2 →ₗ[ℝ] ℝ, ∀ x, radius x < 1 → ⟪u, fieldAt hμ hcf.1 2 v x⟫ = L x := by
  let L : Point 2 →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪u, descendant hμ hcf.1 2 x v⟫
      map_add' := fun x y => by rw [descendant_add_direction hμ hcf hv, inner_add_right]
      map_smul' := fun c x => by
        rw [descendant_smul_direction hμ hcf hv]
        exact real_inner_smul_right u _ c }
  exact ⟨L, fun _ hx => linear_value hμ hcf hu hv hx⟩

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
