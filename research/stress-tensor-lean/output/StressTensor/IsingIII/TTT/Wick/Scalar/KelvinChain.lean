module

public import StressTensor.IsingIII.TTT.Wick.Scalar.KelvinRow
public import StressTensor.IsingIII.TTT.Wick.Scalar.AffineCoordinate

/-! Local transformation of the first two scalar derivatives. The
inversion law is needed only as an equality of germs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint
open StressTensor.Conservation.Inversion (row row_eq row_radial frame_eq derivative_row
  differentiable_inv differentiable_sq derivative_sq)
open scoped Topology ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ}

/-- The inverse differential sends a coordinate vector to the polynomial
row of the frame. The equality need only hold on a neighborhood of x. -/
theorem kelvin_chain (hx : x ≠ 0) (hg : DifferentiableAt ℝ g x)
    (he : ∀ᶠ z in 𝓝 x, f (Kelvin.inv z) = g z) (i : Index) :
    fderiv ℝ f (Kelvin.inv x) (Pi.single i 1) = fderiv ℝ g x (row x i) := by
  have hd := differentiable_inv (inv_ne hx)
  have ht : Tendsto Kelvin.inv (𝓝 (Kelvin.inv x)) (𝓝 x) := by
    simpa only [Kelvin.inv_inv] using hd.continuousAt.tendsto
  have he' : f =ᶠ[𝓝 (Kelvin.inv x)] g ∘ Kelvin.inv := by
    filter_upwards [ht.eventually he] with y hy
    simpa only [Function.comp_apply, Kelvin.inv_inv] using hy
  have hg' : DifferentiableAt ℝ g (Kelvin.inv (Kelvin.inv x)) := by rwa [Kelvin.inv_inv]
  rw [he'.fderiv_eq, fderiv_comp _ hg' hd,
    ContinuousLinearMap.comp_apply, Kelvin.inv_inv, kelvin_derivative hx]

def firstKelvin (g : Point 2 → ℝ) (j : Index) (x : Point 2) : ℝ :=
  radius x * (fderiv ℝ g x (row x j) - x j * g x)

theorem kelvin_first (hx : x ≠ 0) (hg : DifferentiableAt ℝ g x)
    (he : ∀ᶠ z in 𝓝 x, f (Kelvin.inv z) = radius z * g z) (j : Index) :
    fderiv ℝ f (Kelvin.inv x) (Pi.single j 1) = firstKelvin g j x := by
  have hh : DifferentiableAt ℝ (fun z => radius z * g z) x := (radius_diff hx).mul hg
  rw [kelvin_chain hx hh he j, fderiv_fun_mul (radius_diff hx) hg,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, radius_row hx, firstKelvin]
  ring

theorem firstKelvin_diff (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g x) (j : Index) :
    DifferentiableAt ℝ (firstKelvin g j) x := by
  have hD := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold firstKelvin
  exact (radius_diff hx).mul ((hD.clm_apply (row_diff x j)).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt.mul (hg.differentiableAt (by simp))))

theorem kelvin_second (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ᶠ z in 𝓝 x, f (Kelvin.inv z) = radius z * g z) (i j : Index) :
    fderiv ℝ (fun u => fderiv ℝ f u (Pi.single j 1)) (Kelvin.inv x) (Pi.single i 1) =
      fderiv ℝ (firstKelvin g j) x (row x i) := by
  refine kelvin_chain hx (firstKelvin_diff hx hg j) ?_ i
  have hc : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  filter_upwards [eventually_ne_nhds hx, hc.eventually (by simp), he.eventually_nhds] with z hz hg' he'
  exact kelvin_first hz (hg'.differentiableAt (by simp)) he' j

/-- Differentiating the weight, inverse frame, and first gradient along
the polynomial row gives the full second-order correction. -/
theorem firstKelvin_row (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g x) (i j : Index) :
    fderiv ℝ (firstKelvin g j) x (row x i) =
      radius x * (fderiv ℝ (fderiv ℝ g) x (row x i) (row x j) -
        3 * x i * fderiv ℝ g x (row x j) - 3 * x j * fderiv ℝ g x (row x i) +
        3 * x i * x j * g x +
        (1 : Tensor) i j * (-2 * sqLength x * fderiv ℝ g x x - sqLength x * g x)) := by
  have hD := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hf := hg.differentiableAt (by simp)
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt
  have ha : DifferentiableAt ℝ (fun u => fderiv ℝ g u (row u j)) x :=
    hD.clm_apply (row_diff x j)
  have hb : DifferentiableAt ℝ (fun u => u j * g u) x := hc.mul hf
  have hs : DifferentiableAt ℝ (fun u => fderiv ℝ g u (row u j) - u j * g u) x := ha.sub hb
  unfold firstKelvin
  rw [fderiv_fun_mul (radius_diff hx) hs, fderiv_fun_sub ha hb, fderiv_clm_apply hD (row_diff x j),
    fderiv_fun_mul hc hf, (hasFDerivAt_apply j x).fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.proj_apply, radius_row hx, row_derivative,
    row_entry, map_add, map_smul]
  ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
