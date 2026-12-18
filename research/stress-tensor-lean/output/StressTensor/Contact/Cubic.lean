module

public import StressTensor.Contact.Charge
public import StressTensor.Template
public import UniqueCFT.Lattice.Report.Spatial.CubeAxes
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Abel

/-! A local tensor need only have zero trace, diagonal exchange symmetry
and a single odd mirror for each off-diagonal entry. When it is tested
against a cubic scalar at the same center every magnetic charge vanishes.
The argument also applies to finite-volume conditional predictions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Report.Spatial (Cube)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

/-- The center is the origin. Translation is handled on the joint expectation. -/
structure Cubic (S : Finset Site) (B : SpinConfiguration → Tensor) : Prop where
  support : ∀ i j, SpinLocal S (fun σ => B σ i j)
  trace : ∀ σ, (B σ).trace = 0
  exchange : ∀ σ i j, B (σ ∘ (Cube.exchange i j).site) i i = B σ j j
  odd : ∀ σ i j, i ≠ j → B (σ ∘ (Cube.axisReflection i).site) i j = -B σ i j
  even : ∀ σ, B (fun d => !(σ d)) = B σ

variable {ν : CriticalState} {L : Functional} {K : ℝ} {S T : Finset Site}
    {B : SpinConfiguration → Tensor} {W : SpinConfiguration → ℝ}

def CubicScalar (W : SpinConfiguration → ℝ) : Prop :=
  ∀ (a : Cube) (σ : SpinConfiguration), W (σ ∘ a.site) = W σ

theorem Cubic.component_zero (hB : Cubic S B) (hL : Magnetic ν L K)
    (hd : SignedDeterminant ν) (hW : SpinLocal T W) (hw : CubicScalar W) (i j : Fin 3) :
    L (fun σ => B σ i j * W σ) = 0 := by
  by_cases hij : i = j
  · subst j
    have hdiag (k : Fin 3) : L (fun σ => B σ k k * W σ) = L (fun σ => B σ i i * W σ) := by
      have h := charge_cube hL hd (Cube.exchange i k) ((hB.support i i).product hW)
      simpa only [hB.exchange, hw _] using h
    have ht : (∑ k, (fun σ => B σ k k * W σ)) = (0 : SpinConfiguration → ℝ) := by
      funext σ
      simp only [Finset.sum_apply, ← Finset.sum_mul, Pi.zero_apply]
      change (B σ).trace * W σ = 0
      rw [hB.trace, zero_mul]
    have he := congrArg L ht
    rw [map_sum, map_zero] at he
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  apply charge_zero_of_odd hL hd (Cube.axisReflection i) ((hB.support i j).product hW)
  intro σ
  rw [hB.odd σ i j hij, hw, neg_mul]

theorem Cubic.charge_zero (hB : Cubic S B) (hL : Magnetic ν L K)
    (hd : SignedDeterminant ν) (hW : SpinLocal T W) (hw : CubicScalar W) (A : Tensor) :
    L (fun σ => contract (B σ) A * W σ) = 0 := by
  have he : (fun σ => contract (B σ) A * W σ) =
      ∑ i, ∑ j, A i j • (fun σ => B σ i j * W σ) := by
    funext σ
    rw [contract_comm]
    simp only [contract, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [he]
  simp only [map_sum, map_smul, hB.component_zero hL hd hW hw, smul_zero,
    Finset.sum_const_zero]

theorem Cubic.local_contract (hB : Cubic S B) (A : Tensor) :
    SpinLocal S (fun σ => contract (B σ) A) := by
  intro σ τ h
  have he : B σ = B τ := Matrix.ext fun i j => hB.support i j σ τ h
  exact congrArg (fun X => contract X A) he

/-- A complete cubical shell, with no choice of a preferred site. This also
covers the innermost shell and cutoffs that depend only on the radius. -/
def radialWindow (n : ℕ) (w : ℕ → ℝ) (σ : SpinConfiguration) :=
  ∑ x ∈ box n, w (latticeRadius x) * spinValue σ x

theorem radial_local (n : ℕ) (w : ℕ → ℝ) : SpinLocal (box n) (radialWindow n w) := by
  intro σ τ h
  exact Finset.sum_congr rfl fun x hx => by simp only [spinValue, h x hx]

theorem radial_cubic (n : ℕ) (w : ℕ → ℝ) : CubicScalar (radialWindow n w) := by
  intro a σ
  unfold radialWindow
  refine Finset.sum_equiv a.site (a.mem_box n · |>.symm) ?_
  intro x _
  rw [cube_radius]
  rfl

theorem radial_odd (n : ℕ) (w : ℕ → ℝ) (σ : SpinConfiguration) :
    radialWindow n w (fun x => !(σ x)) = -radialWindow n w σ := by
  simp only [radialWindow, flip_spin, mul_neg, Finset.sum_neg_distrib]

end StressTensor.Contact
end
