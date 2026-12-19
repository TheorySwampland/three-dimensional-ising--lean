module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Scaling
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Linear
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic.Main
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The possible pairings with primaries at energies two and one are
linear and quadratic, respectively. In each case the weighted divergence
on the punctured ball forces all entries to vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.Conservation.Inversion
open QFTModel.Ising3D.QuantumFieldTheory

variable (f : Components) (hs : ∀ i j x, f i j x = f j i x) (ht : ∀ x, (∑ i, f i i x) = 0)

include hs ht in
theorem linear_rigidity
    (hl : ∀ i j, ∃ L : Point 2 →ₗ[ℝ] ℝ, ∀ x, radius x < 1 → f i j x = L x)
    (hd : ∀ {x}, x ≠ 0 → radius x < 1/4 → ∀ j,
      divergence (fun i k z => sqLength z ^ ((2:ℝ) - 3) * f i k z) x j = 0) :
    ∀ i j x, radius x < 1 → f i j x = 0 := by
  choose L hL using hl
  let g : Components := fun i j x => L i j x
  have hg (i j x) : DifferentiableAt ℝ (g i j) x :=
    (L i j).toContinuousLinearMap.hasFDerivAt.differentiableAt
  have hv (x j) : divergence g x j = ∑ i, L i j (axis i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : HasFDerivAt (g i j) (L i j).toContinuousLinearMap x :=
      (L i j).toContinuousLinearMap.hasFDerivAt
    rw [Conservation.Inversion.slope, h.fderiv]
    rfl
  have hc (t : ℝ) (i j x) : g i j (t • x) = t ^ (0+1) * g i j x := by
    simp [g]
  have hc' (t : ℝ) (j x) : divergence g (t • x) j = t ^ (0:ℕ) * divergence g x j := by
    rw [hv, hv, pow_zero, one_mul]
  obtain ⟨hs', _, he⟩ := homogeneous_equation g 0 hg hc hc' hL hs ht hd
  have hz := linear_zero L hs' (fun x j => by
    have h := he x j
    rw [hv, show 2 * (3 - (2:ℝ)) = 2 by norm_num] at h
    exact h)
  intro i j x hx
  exact (hL i j x hx).trans (hz i j x)

private theorem bilinear_slope (B : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ)
    (hb : ∀ x y, B x y = B y x) (x : Point 2) :
    DifferentiableAt ℝ (fun z => B z z) x ∧
    ∀ i, Conservation.Inversion.slope x i (fun z => B z z) = 2 * B (axis i) x := by
  let C : Point 2 →L[ℝ] Point 2 →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  have h : HasFDerivAt (fun z => B z z) (C x + C.flip x) x :=
    C.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  refine ⟨h.differentiableAt, fun i => ?_⟩
  rw [Conservation.Inversion.slope, h.fderiv]
  change B x (axis i) + B (axis i) x = _
  rw [hb x, two_mul]

include hs ht in
theorem quadratic_rigidity
    (hl : ∀ i j, ∃ B : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      ∀ x, radius x < 1 → f i j x = B x x)
    (hd : ∀ {x}, x ≠ 0 → radius x < 1/4 → ∀ j,
      divergence (fun i k z => sqLength z ^ ((1:ℝ) - 3) * f i k z) x j = 0) :
    ∀ i j x, radius x < 1 → f i j x = 0 := by
  choose B hb hB using hl
  let g : Components := fun i j x => B i j x x
  have hg (i j x) : DifferentiableAt ℝ (g i j) x :=
    (bilinear_slope (B i j) (hb i j) x).1
  have hv (x j) : divergence g x j = 2 * ∑ i, B i j (axis i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (bilinear_slope (B i j) (hb i j) x).2 i
  have hc (t : ℝ) (i j x) : g i j (t • x) = t ^ (1+1) * g i j x := by
    simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hc' (t : ℝ) (j x) : divergence g (t • x) j = t ^ (1:ℕ) * divergence g x j := by
    rw [hv, hv, pow_one, mul_left_comm t]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  obtain ⟨hs', ht', he⟩ := homogeneous_equation g 1 hg hc hc' hB hs ht hd
  have hz := quadratic_zero B hb hs' ht' (fun x j => by
    have h := he x j
    rw [hv] at h
    dsimp only [g] at h
    linarith only [h])
  intro i j x hx
  exact (hB i j x hx).trans (hz i j x)

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
