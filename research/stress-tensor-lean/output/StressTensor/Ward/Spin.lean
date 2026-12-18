module

public import StressTensor.Ward.Difference
import NonzeroQFT.Magnetization
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Exact summation by parts for translations of the original spins.
At a fixed mesh no continuum derivative is applied to a lattice spin. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)

variable {a : ℝ}

/-- Central spatial difference, in physical coordinates, of the raw spin. -/
def spinDifference (a : ℝ) (d : Fin 3) (σ : SpinConfiguration) (x : Site) : ℝ :=
  (spinValue σ (x + Pi.single d 1) - spinValue σ (x - Pi.single d 1)) / (2 * a)

theorem lattice_add (a : ℝ) (x y : Site) :
    latticePoint a (x + y) = latticePoint a x + latticePoint a y := by
  ext i
  simp [latticePoint, mul_add]

theorem lattice_axis (a : ℝ) (d : Fin 3) :
    latticePoint a (Pi.single d 1) = a • Pi.single d 1 := by
  ext i
  by_cases h : i = d <;> simp [latticePoint, h]

theorem shifted_hasSum (ha : 0 < a) (σ : SpinConfiguration) (g : RealTest) (y : Site) :
    HasSum (fun x => a ^ 3 * spinValue σ (x + y) * g (latticePoint a x))
      (rawMagnetization a σ (g.compSubConstCLM ℝ (latticePoint a y))) := by
  have hm : IsMagnetizationAtMesh a := isMagnetizationAtMesh ha
  have he := hasSum_apply (hm.1 σ) (g.compSubConstCLM ℝ (latticePoint a y))
  refine ((Equiv.addRight y).hasSum_iff.mpr he).congr_fun fun x => ?_
  change _ = (a ^ 3 * spinValue σ (x + y)) *
    g (latticePoint a (x + y) - latticePoint a y)
  rw [lattice_add, add_sub_cancel_right]

/-- Reindexing by ±e_d gives the symmetric summation-by-parts identity
with no remainder, also for Schwartz tests without compact support. -/
theorem difference_hasSum (ha : 0 < a) (σ : SpinConfiguration) (g : RealTest) (d : Fin 3) :
    HasSum (fun x => a ^ 3 * spinDifference a d σ x * g (latticePoint a x))
      (rawMagnetization a σ (central a d g)) := by
  let e : Site := Pi.single d 1
  have ht : central a d g =
      (2 * a)⁻¹ • (g.compSubConstCLM ℝ (latticePoint a e) -
        g.compSubConstCLM ℝ (latticePoint a (-e))) := by
    have hn : latticePoint a (-e) = -latticePoint a e := by ext i; simp [latticePoint]
    ext x
    rw [central_apply, smul_apply, smul_eq_mul, sub_apply,
      SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply, hn,
      sub_neg_eq_add, show latticePoint a e = _ from lattice_axis a d]
    ring
  rw [ht, map_smul, smul_eq_mul, map_sub]
  refine (((shifted_hasSum ha σ g e).sub (shifted_hasSum ha σ g (-e))).mul_left
    (2 * a)⁻¹).congr_fun fun x => ?_
  simp only [spinDifference, sub_eq_add_neg, e]
  ring

/-- A product of a velocity component and a magnetic test. -/
def flux (v : Fin 3 → RealTest) (f : RealTest) (d : Fin 3) : RealTest :=
  SchwartzMap.smulLeftCLM ℝ (v d) f

theorem flux_apply (v : Fin 3 → RealTest) (f : RealTest) (d : Fin 3) (x : Point 2) :
    flux v f d x = v d x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (v d).hasTemperateGrowth f x

theorem flux_compact (v : Fin 3 → RealTest) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (d : Fin 3) :
    HasCompactSupport (flux v f d : Point 2 → ℝ) := by
  rw [show (flux v f d : Point 2 → ℝ) = _ from funext (flux_apply v f d)]
  exact hf.mul_left (f := fun x => v d x)

/-- The finite mesh test corresponding to one insertion of the displacement
and the scalar gain. -/
def discreteTest (w a : ℝ) (v : Fin 3 → RealTest) (f : RealTest) : RealTest :=
  (∑ d, central a d (flux v f d)) +
    (w / 3) • SchwartzMap.smulLeftCLM ℝ (divergence v) f

/-- One changed spin in the original lattice variables. The displacement
uses only nearest neighbors. The gain multiplies the original spin. -/
def spinAction (w a : ℝ) (v : Fin 3 → RealTest) (f : RealTest) (σ : SpinConfiguration) : ℝ :=
  (∑ d : Fin 3, ∑' x : Site,
    a ^ 3 * spinDifference a d σ x * (v d (latticePoint a x) * f (latticePoint a x))) +
    w / 3 * ∑' x : Site, a ^ 3 * spinValue σ x *
      (divergence v (latticePoint a x) * f (latticePoint a x))

theorem spin_action_eq (ha : 0 < a) (w : ℝ) (v : Fin 3 → RealTest)
    (f : RealTest) (σ : SpinConfiguration) :
    spinAction w a v f σ = rawMagnetization a σ (discreteTest w a v f) := by
  rw [spinAction, discreteTest, map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    simpa only [flux_apply] using (difference_hasSum ha σ (flux v f d) d).tsum_eq
  · have hmag (g : RealTest) : rawMagnetization a σ g =
        ∑' x : Site, a ^ 3 * spinValue σ x * g (latticePoint a x) :=
      ConstructiveQFT.Model.Ising3D.ScalingLimit.rawMagnetization_apply_eq_tsum ha σ g
    rw [hmag]
    simp only [SchwartzMap.smulLeftCLM_apply_apply (divergence v).hasTemperateGrowth,
      smul_eq_mul]

end StressTensor.Ward
end
