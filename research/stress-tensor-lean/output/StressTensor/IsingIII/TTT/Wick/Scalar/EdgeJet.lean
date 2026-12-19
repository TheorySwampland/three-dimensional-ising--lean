module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Jet

/-! Finite linear combinations of arrival jets remain smooth in the
other endpoint. Any number of departure derivatives commute with the
corresponding constant coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open scoped Topology ContDiff

variable {x y : Point 2}

theorem scalarProp_smooth (hxy : x ≠ y) : ContDiffAt ℝ ∞ (scalarProp x) y := by
  rw [scalarProp_eq]
  exact ((jet_smooth (sub_ne_zero.mpr hxy) []).comp y
    (f := fun z => x - z) (contDiffAt_const.sub contDiffAt_id)).div_const _

theorem edge_smooth (hxy : x ≠ y) (l r : List Index) :
    ContDiffAt ℝ ∞ (fun u => edge scalarProp u y l r) x := by
  have he : (fun u => edge scalarProp u y l r) =ᶠ[𝓝 x]
      (fun u => (-1 : ℝ) ^ r.length * jet (l ++ r) (u - y) / (4 * Real.pi)) := by
    filter_upwards [eventually_ne_nhds hxy] with u hu
    rw [edge_eq, scalarProp_eq, endpoint_scalar hu]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact (contDiffAt_const.mul ((jet_smooth (sub_ne_zero.mpr hxy) (l ++ r)).comp x
    (f := fun u => u - y) (contDiffAt_id.sub contDiffAt_const))).div_const _

theorem atPoint_const_mul (c : ℝ) (f : Point 2 → ℝ) (x : Point 2) :
    atPoint (fun u => c * f u) x = c • atPoint f x := by
  have he (w : List Index) : differentiate w (fun u => c * f u) = c • differentiate w f := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      funext y
      simp only [differentiate, ih, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  funext i
  rw [atPoint, he]
  rfl

private theorem differentiate_sum (hxy : x ≠ y) (c : Port → ℝ) (w : List Index) :
    differentiate w (fun u => ∑ a, c a * atPoint (scalarProp u) y a) x =
      ∑ a, c a * edge scalarProp x y w (word a) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have he : differentiate w (fun u => ∑ a, c a * atPoint (scalarProp u) y a) =ᶠ[𝓝 x]
        (fun u => ∑ a, c a * edge scalarProp u y w (word a)) :=
      (eventually_ne_nhds hxy).mono fun _ hu => ih hu
    have hd (a : Port) : DifferentiableAt ℝ (fun u => edge scalarProp u y w (word a)) x :=
      (edge_smooth hxy w (word a)).differentiableAt (by simp)
    simp only [differentiate]
    rw [he.fderiv_eq,
      fderiv_fun_sum (A := fun a u => c a * edge scalarProp u y w (word a))
        (fun a _ => (hd a).const_mul _), sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fderiv_const_mul (hd a) (c a), smul_apply]
    rfl

theorem atPoint_sum (hxy : x ≠ y) (c : Port → ℝ) (i : Port) :
    atPoint (fun u => ∑ a, c a * atPoint (scalarProp u) y a) x i =
      ∑ a, c a * line x y i a :=
  differentiate_sum hxy c (word i)

end StressTensor.IsingIII.TTT.Wick.Scalar
end
