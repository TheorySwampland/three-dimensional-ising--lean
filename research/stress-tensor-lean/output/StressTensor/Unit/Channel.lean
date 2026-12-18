module

public import StressTensor.Unit.Scale
public import StressTensor.Unit.Magnetic
public import StressTensor.Measurement.Triple.Shear
public import StressTensor.Mirror.Component
import StressTensor.Agreement.Variable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The two raw one-ring observables used in the exterior estimate are
measured by the corresponding two matrix polarizations. The minus sign
comes from the microscopic tensor convention. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing StressTensor.Measurement
open scoped Topology

inductive Channel where
  | bond
  | face

namespace Channel

def raw : Channel → SpinConfiguration → ℝ
  | .bond => Mirror.diagonal
  | .face => Mirror.face

def polarization : Channel → Tensor
  | .bond => shear
  | .face => symmetricProbe 1

def amount : Channel → ℝ × ℝ → ℝ
  | .bond => Prod.fst
  | .face => Prod.snd

variable (j : Channel) {K : MixedKernel} {Δ : ℝ} {ν : CriticalState}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ}

theorem support : SpinLocal (box 1) j.raw := by
  cases j
  · exact (Contact.bond_local 0).sub (Contact.bond_local 1)
  exact Contact.average_local 0 1 (by decide)

theorem test_exists (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) :
    Nonempty (PolarizedWindow K j.polarization) := by
  cases j
  · exact exists_shear_window h3 hd
  exact exists_face_window h3 hd

private theorem shift_bond (σ : SpinConfiguration) (x : Site) (i : Fin 3) :
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.bond (fun y => σ (y+x)) 0 i =
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.bond σ x i := by
  simp only [QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.bond,
    spinValue, zero_add, zero_sub, neg_add_eq_sub, add_comm (Pi.single i (1 : ℤ)) x]

private theorem shift_face (σ : SpinConfiguration) (x y : Site) (i k : Fin 3) :
    faceDifference (fun u => σ (u+x)) y i k = faceDifference σ (y + x) i k := by
  have he (u v : Site) : u + v + x = u + x + v := add_right_comm _ _ _
  simp only [faceDifference, spinValue, he]

private theorem shift_average (σ : SpinConfiguration) (x : Site) (i k : Fin 3) :
    faceAverage (fun u => σ (u+x)) 0 i k = faceAverage σ x i k := by
  have he (u v : Site) : u - v + x = (u + x) - v := by abel
  simp only [faceAverage, shift_face, he, zero_add]

theorem contraction (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) :
    contract j.polarization (latticeTensor ℓ σ x) =
      -shiftReading x j.raw σ / j.amount ℓ := by
  cases j
  · simp only [polarization, shear_lattice, amount, raw, shiftReading, Mirror.diagonal,
      bondDifference, shift_bond]
  rw [polarization, symmetricProbe_lattice]
  simp only [latticeTensor, Matrix.of_apply, amount, raw,
    shiftReading, Mirror.face, shift_average, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]

/-- The fixed exterior test gives a raw reading at *every* real radius. -/
theorem window_raw (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (w : PolarizedWindow K j.polarization) (ℓ : ℝ × ℝ) {R : ℝ} (hr : 0 < R) :
    window ν z w.ρ w.f R j.raw / j.amount ℓ =
      -smearedMoment ν z ℓ R⁻¹ w.H w.f := by
  rw [smearedMoment, tsum_eq_sum (s := box ⌊R⌋₊), window, Finset.sum_div, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul, ← integral_div, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [PolarizedWindow.H, contract_comm (latticeTensor ℓ _ _),
      contract_smul_left, j.contraction, magnetic]
    ring
  intro x hx
  have hz : w.ρ (latticePoint R⁻¹ x) = 0 := by
    by_contra h
    exact hx (central_site hr (w.inner _ (subset_tsupport _ h)))
  simp [PolarizedWindow.H, hz, contract]

/-- The nonzero magnetic readout needed for the scalar calibration follows
already from the moving lattice limits in the varying shear units. -/
theorem raw_limit (hm : MovingScaleLimit ν z L K) (w : PolarizedWindow K j.polarization) :
    Tendsto (fun R : ℝ => window ν z w.ρ w.f R j.raw / j.amount (L R))
      atTop (𝓝 (-(∫ p, polarizedIntegrand K j.polarization w.ρ w.f p))) := by
  have hs := (Agreement.variable_limit (ν := ν) (z := z) (L := L) (K := K)
    hm w.test w.family w.separated_test).2
  refine (hs.comp tendsto_inv_atTop_nhdsGT_zero).neg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Function.comp_apply, inv_inv]
  exact (j.window_raw ν z w _ hR).symm

end Channel
end StressTensor.Unit
end
