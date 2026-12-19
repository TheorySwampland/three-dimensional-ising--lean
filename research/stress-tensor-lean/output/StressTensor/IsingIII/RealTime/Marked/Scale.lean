module

public import StressTensor.IsingIII.RealTime.Marked.Lorentz
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! Exactly one tensor slot in the product carries no test weight.
Its dimension cancels the three real integration variables there.
The magnetic test factors cancel the remaining Jacobian. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Marked

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.Foundation.Tube (forwardTube ForwardDirection)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (approach HasBoundaryValue)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Continues orderedLabels orderedTube wickFactor)

variable {n : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open UniqueCFT.Radial (planeTurn)
open Primary.Frame (rotation rotation_apply rotation_orthogonal)

theorem scale_weight (n : ℕ) (Δ r : ℝ) (hr : 0 < r) :
    (((r ^ (-(3 + (n : ℝ) * Δ)) : ℝ) : ℂ) * ((r ^ (Δ - 3) : ℝ) : ℂ) ^ n) *
      ((r ^ Module.finrank ℝ (Config 2 (n+1)) : ℝ) : ℂ) = 1 := by
  have hd : Module.finrank ℝ (Config 2 (n+1)) = (n+1) * 3 := by
    simp [Config, Point, Module.finrank_pi_fintype]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hd,
    ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast r ((n+1)*3),
    ← Real.rpow_add hr, ← Real.rpow_add hr]
  have he : -(3 + (n : ℝ)*Δ) + (Δ-3)*(n : ℝ) + (((n+1)*3 : ℕ) : ℝ) = 0 := by
    push_cast
    ring
  rw [he, Real.rpow_zero, Complex.ofReal_one]

theorem tensor_scale (k : Fin (n+1)) (c r : ℝ) (hr : 0 < r)
    (f g : Fin (n+1) → 𝓢(Point 2, ℂ))
    (hg : ∀ u x, g u x = (if u = k then (1 : ℂ) else (c : ℂ)) * f u (r⁻¹ • x))
    (x : Config 2 (n+1)) :
    SchwartzMap.productTensor g (r • x) = (c : ℂ) ^ n * SchwartzMap.productTensor f x := by
  simp only [SchwartzMap.productTensor_apply, Pi.smul_apply, hg,
    inv_smul_smul₀ hr.ne', Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succAbove (fun u => if u = k then (1 : ℂ) else (c : ℂ)) k]
  simp [Fin.succAbove_ne]

theorem approach_scale (r ε : ℝ) (η x : Config 2 n) :
    approach (r • x) (r • η) ε = r • approach x η ε := by
  funext i j
  simp only [approach, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem identity_sum (A : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :
    (∑ a, ∑ b, (((1 : Tensor) a i : ℂ) * ((1 : Tensor) b j : ℂ)) * A a b) = A i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [Matrix.one_apply, ha]
  · simp

variable (D : Source h p ha) (M : Unit.Model μ R p) (k : Fin (n+1))
variable (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)

include hℓ hT

theorem scale_integral (r : ℝ) (hr : 0 < r)
    (F G : Test 2 (n+1)) (hg : ∀ x, G (r • x) = ((r ^ (Δ - 3) : ℝ) : ℂ) ^ n * F x)
    (i j : Fin 3) {η : Config 2 (n+1)} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, kernel D M k i j (approach x (r • η) ε) * G x) =
      ∫ x, kernel D M k i j (approach x η ε) * F x := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 (n+1))) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin (n+1) => (volume : Measure (Point 2)))
  let B := ((r ^ (-(3 + (n : ℝ) * Δ)) : ℝ) : ℂ) * ((r ^ (Δ - 3) : ℝ) : ℂ) ^ n
  let H := fun x => kernel D M k i j (approach x η ε) * F x
  have he (x : Config 2 (n+1)) :
      kernel D M k i j (approach (r • x) (r • η) ε) * G (r • x) = B * H x := by
    rw [approach_scale, scaled D M k hℓ hT r hr i j _ (IsingI.approach_mem_forwardTube hη hε x), hg]
    dsimp only [B, H]
    ring
  refine Eq.trans (b := ∫ x, B * H (r⁻¹ • x)) ?_ ?_
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simpa only [smul_inv_smul₀ hr.ne'] using he (r⁻¹ • x)
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume H hr.le,
    Complex.real_smul, ← mul_assoc, show B * ((r ^ Module.finrank ℝ (Config 2 (n+1)) : ℝ) : ℂ) = 1
      from scale_weight n Δ r hr, one_mul]

theorem scale_moments (r : ℝ) (hr : 0 < r) :
    Transport.Moments (D.wightman M) 1 (fun x => r⁻¹ • x) (r ^ (Δ - 3)) := by
  intro m
  cases m with
  | zero => exact fun k => k.elim0
  | succ n =>
    intro k f g hg i j
    obtain ⟨η,hη⟩ := direction (n+1)
    rw [identity_sum (fun a b => D.wightman M (n+1) (Transport.mark k a b)
      (SchwartzMap.productTensor g)) i j]
    refine tendsto_nhds_unique (hasBoundaryValue D M k i j _ η hη) ?_
    refine (hasBoundaryValue D M k i j (SchwartzMap.productTensor g) _
      (GNS.forward_smul hr hη)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact scale_integral D M k hℓ hT r hr _ _ (tensor_scale k _ r hr f g hg) i j hη hε

end StressTensor.IsingIII.RealTime.Marked
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Marked.scale_weight
#check @StressTensor.IsingIII.RealTime.Marked.tensor_scale
#check @StressTensor.IsingIII.RealTime.Marked.approach_scale
#check @StressTensor.IsingIII.RealTime.Marked.identity_sum
#check @StressTensor.IsingIII.RealTime.Marked.scale_integral
#check @StressTensor.IsingIII.RealTime.Marked.scale_moments

#print axioms StressTensor.IsingIII.RealTime.Marked.scale_weight
#print axioms StressTensor.IsingIII.RealTime.Marked.tensor_scale
#print axioms StressTensor.IsingIII.RealTime.Marked.approach_scale
#print axioms StressTensor.IsingIII.RealTime.Marked.identity_sum
#print axioms StressTensor.IsingIII.RealTime.Marked.scale_integral
#print axioms StressTensor.IsingIII.RealTime.Marked.scale_moments
