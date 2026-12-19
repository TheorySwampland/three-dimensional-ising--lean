module

public import StressTensor.IsingIII.TTT.Wick.Scalar.AffineCoordinate
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Local transport of the scalar two-jet under an orthogonal similarity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology ContDiff

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem pull_first {x y : Point 2} {f g : Point 2 → ℝ} {T : Point 2 → Point 2}
    {L : Point 2 →L[ℝ] Point 2} (hL : ∀ z, HasFDerivAt T L z) (hy : T y = x)
    (hg : ContDiffAt ℝ ∞ g x) (hf : f =ᶠ[𝓝 y] g ∘ T) :
    fderiv ℝ f =ᶠ[𝓝 y] fun z => (fderiv ℝ g (T z)).comp L := by
  have ht := (hL y).continuousAt.tendsto
  rw [hy] at ht
  have h₁ : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  filter_upwards [hf.fderiv (𝕜 := ℝ), ht.eventually (h₁.eventually (by simp))] with z he hz
  rw [he, ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hL z)).fderiv]

private theorem pull_second {x y : Point 2} {f g : Point 2 → ℝ} {T : Point 2 → Point 2}
    {L : Point 2 →L[ℝ] Point 2} (hL : ∀ z, HasFDerivAt T L z) (hy : T y = x)
    (hg : ContDiffAt ℝ ∞ g x) (hf : f =ᶠ[𝓝 y] g ∘ T) (i j : Index) :
    atPoint f y (second i j) =
      fderiv ℝ (fderiv ℝ g) x (L (Pi.single i 1)) (L (Pi.single j 1)) := by
  have he : (fun z => fderiv ℝ f z (Pi.single j 1)) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ g ∘ T) z (L (Pi.single j 1))) :=
    (pull_first hL hy hg hf).mono fun _ hz => DFunLike.congr_fun hz (Pi.single j 1)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) (T y) := by
    rw [hy]
    exact (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hc := hg'.hasFDerivAt.comp y (hL y)
  change fderiv ℝ (fun z => fderiv ℝ f z (Pi.single j 1)) y (Pi.single i 1) = _
  rw [he.fderiv_eq, fderiv_clm_apply hc.differentiableAt (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, hc.fderiv, ContinuousLinearMap.comp_apply, hy]

/-- Under a similarity, the two-jet transforms by the inverse scale in
each derivative index. The identity of the underlying functions is local. -/
theorem atPoint_affine (x : Point 2) {Q : Tensor} (hQ : Q.transpose * Q = 1)
    {r : ℝ} (hr : 0 < r) (v : Point 2) {f g : Point 2 → ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (he : ∀ᶠ z in 𝓝 x, f (r • Q.mulVec z + v) = g z) :
    atPoint f (r • Q.mulVec x + v) = act (affine Q r) (atPoint g x) := by
  let L : Point 2 →L[ℝ] Point 2 := r⁻¹ • Q.transpose.toLin'.toContinuousLinearMap
  let T (z : Point 2) := L (z - v)
  let y : Point 2 := r • Q.mulVec x + v
  have hL (z : Point 2) : HasFDerivAt T L z := by
    have hd := L.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const v)
    exact hd
  have hy : T y = x := by
    change r⁻¹ • Q.transpose.mulVec (r • Q.mulVec x + v - v) = x
    rw [add_sub_cancel_right, mulVec_smul, mulVec_mulVec, hQ, one_mulVec, inv_smul_smul₀ hr.ne']
  have ht := (hL y).continuousAt.tendsto
  rw [hy] at ht
  have hf : f =ᶠ[𝓝 y] g ∘ T := by
    filter_upwards [ht.eventually he] with z hz
    change f (r • Q.mulVec (r⁻¹ • Q.transpose.mulVec (z - v)) + v) = _ at hz
    rw [mulVec_smul, mulVec_mulVec, mul_eq_one_symm hQ, one_mulVec, smul_inv_smul₀ hr.ne',
      sub_add_cancel] at hz
    exact hz
  have hLi (i : Index) : L (Pi.single i 1) = r⁻¹ • Q.transpose.mulVec (Pi.single i 1) := rfl
  funext a
  rcases a with _ | (i | ⟨i, j⟩)
  · exact he.self_of_nhds
  · change fderiv ℝ f y (Pi.single i 1) = _
    rw [(pull_first hL hy hg hf).self_of_nhds, ContinuousLinearMap.comp_apply,
      hy, hLi, map_smul, smul_eq_mul, fderiv_transform]
    simp [act, affine, direction]
  · change atPoint f y (second i j) = _
    rw [pull_second hL hy hg hf, hLi, hLi, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, fderiv_transform₂ hg]
    simp [act, affine, correction, sq, mul_assoc]

end StressTensor.IsingIII.TTT.Wick.Scalar
end
