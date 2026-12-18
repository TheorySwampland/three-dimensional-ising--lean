module

public import StressTensor.Experiment.Basic
import Mathlib.Tactic.Ring

/-! Exact changes of notation between the full physical experiment, the
measurement on a centered scalar window, and the cut-off pairing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum latticeRadius)
open StressTensor.Contact (coarseSide coarseCutoff affineCut coarse)
open scoped Topology

variable {m : ℕ} (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {ρ : RealTest} {a R : ℝ} (H : Point 2 → Tensor) (f : Fin m → RealTest)
    (A : Tensor) (s : ℕ) (M : ℝ)

theorem raw_eq_X (hR : 0 < R) (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1 / 8) :
    raw ν z (fun y => ρ y • A) f s M R⁻¹ = Affine.X ν z ρ f A R s M := by
  rw [raw,inv_inv,tsum_eq_sum (s := box ⌊R⌋₊)]
  · unfold Affine.X Unit.window
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Affine.fixed_smul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)
  intro i hi'
  have hz : ρ (latticePoint R⁻¹ i) = 0 := by
    by_contra hn
    exact hi' (Unit.central_site hR (hi _ (subset_tsupport _ hn)))
  simp [hz,shiftReading,show Affine.fixed ν s M 0 = 0 by
    simpa only [zero_smul] using Affine.fixed_smul ν s M A 0]

theorem magnetic_cut (ha : 0 < a) (o : Site) (σ : SpinConfiguration) :
    Unit.magnetic z f a⁻¹ σ =
      ∏ i, ∑' y, if ⌈(0:ℝ) / a⌉₊ ≤ latticeRadius (y-o) then
        ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0 := by
  simp only [Unit.magnetic,inv_inv,zero_div,Nat.ceil_zero,Nat.zero_le,ite_true]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hx : rawMagnetization a σ (f i) =
      ∑' y, a^3 * spinValue σ y * f i (latticePoint a y) :=
    rawMagnetization_apply_eq_tsum ha σ (f i)
  rw [hx,← tsum_mul_left]
  exact tsum_congr fun _ => by ring

theorem sweep_eq (ω h : ℝ) (ha : 0 < a) :
    sweep ν z H f 1 ω (h,a) = affineCut ν z (coarse ν ω h) H f 0 a := by
  simp only [sweep,one_mul,raw,affineCut,coarse]
  refine tsum_congr fun o => integral_congr_ae (Eventually.of_forall fun σ => ?_)
  exact congrArg (_ * ·) (magnetic_cut z f ha o σ)

theorem project_eq (ht : ∀ x, (H x).trace = 0) : Ward.project H = H := by
  funext x
  rw [Ward.project, ht, zero_div, zero_smul, sub_zero]

theorem project_weight : Ward.project (fun x => ρ x • A) =
    (fun x => ρ x • (A - (A.trace / 3) • (1 : Tensor))) := by
  funext x
  rw [Ward.project,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]

theorem project_support : tsupport (Ward.project H) ⊆ tsupport H := by
  apply closure_mono
  intro x hx
  exact fun he => hx (by simp only [Ward.project,he,Matrix.trace_zero,zero_div,
    zero_smul,sub_zero])

end StressTensor.Experiment
end
