module

public import StressTensor.IsingIII.RealTime.Marked.Action

/-! Real Lorentz transformations of joint Schwartz tests before taking
the boundary. Integrability at every positive displacement allows the
finite tensor sum to pass through the integral. -/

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

theorem direction (n : ℕ) : ∃ η : Config 2 n, ForwardDirection η := by
  obtain ⟨η,hη⟩ := forwardConeAbs_nonempty 2 n
  exact ⟨η,(IsingI.forwardDirection_iff η).mpr hη⟩

theorem tensor_lorentz (L : Tensor) (hL : IsProperOrthochronous L)
    (f g : Fin n → 𝓢(Point 2, ℂ)) (hg : ∀ u x, g u x = f u ((metricAdjoint L).mulVec x))
    (x : Config 2 n) :
    SchwartzMap.productTensor g (fun u => L.mulVec (x u)) = SchwartzMap.productTensor f x := by
  have hi : metricAdjoint L * L = 1 := lorentz_inv_mul_eq_one (Candidate.properMatrix L hL)
  simp only [SchwartzMap.productTensor_apply, hg, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

variable (D : Source h p ha) (M : Unit.Model μ R p) (k : Fin (n+1))

variable (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)

include hℓ hT

theorem lorentz_integral (L : Tensor) (hL : IsProperOrthochronous L)
    (F G : Test 2 (n+1)) (hg : ∀ x, G (fun u => L.mulVec (x u)) = F x)
    (i j : Fin 3) {η : Config 2 (n+1)} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, kernel D M k i j (approach x η ε) * F x) =
      ∑ a, ∑ b, ((L a i : ℂ) * (L b j : ℂ)) *
        ∫ x, kernel D M k a b (approach x (fun u => L.mulVec (η u)) ε) * G x := by
  let Λ := Candidate.properMatrix L hL
  have hv : ForwardDirection (fun u => L.mulVec (η u)) := Candidate.act_direction Λ hη
  let H (a b : Fin 3) (x : Config 2 (n+1)) :=
    ((L a i : ℂ) * (L b j : ℂ)) *
      (kernel D M k a b (approach x (fun u => L.mulVec (η u)) ε) * G x)
  have ht (a b : Fin 3) : Integrable (H a b) :=
    (integrable D M k a b G hv hε).const_mul _
  refine Eq.trans (b := ∫ x, ∑ a, ∑ b, H a b x) ?_ ?_
  · rw [← integral_lorentz_eq_self Λ (fun x => ∑ a, ∑ b, H a b x)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [lorentz D M k hℓ hT L hL (IsingI.approach_mem_forwardTube hη hε x) i j,
      Candidate.act_approach]
    change _ = ∑ a, ∑ b, H a b (fun u => L.mulVec (x u))
    simp only [H, hg, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => ht a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => ht a b)]
  simp only [H, integral_const_mul]

theorem lorentz_moments (L : Tensor) (hL : IsProperOrthochronous L) :
    Transport.Moments (D.wightman M) L (metricAdjoint L).mulVec 1 := by
  intro m
  cases m with
  | zero => exact fun k => k.elim0
  | succ n =>
    intro k f g hg i j
    obtain ⟨η,hη⟩ := direction (n+1)
    have he := tensor_lorentz L hL f g (by simpa only [Complex.ofReal_one, ite_self, one_mul] using hg)
    have hv : ForwardDirection (fun u => L.mulVec (η u)) :=
      Candidate.act_direction (Candidate.properMatrix L hL) hη
    refine tendsto_nhds_unique (hasBoundaryValue D M k i j _ η hη) ?_
    refine (tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ =>
        (hasBoundaryValue D M k a b (SchwartzMap.productTensor g) _ hv).const_mul
          ((L a i : ℂ) * (L b j : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (lorentz_integral D M k hℓ hT L hL _ _ he i j hη hε).symm

end StressTensor.IsingIII.RealTime.Marked
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Marked.direction
#check @StressTensor.IsingIII.RealTime.Marked.tensor_lorentz
#check @StressTensor.IsingIII.RealTime.Marked.lorentz_integral
#check @StressTensor.IsingIII.RealTime.Marked.lorentz_moments

#print axioms StressTensor.IsingIII.RealTime.Marked.direction
#print axioms StressTensor.IsingIII.RealTime.Marked.tensor_lorentz
#print axioms StressTensor.IsingIII.RealTime.Marked.lorentz_integral
#print axioms StressTensor.IsingIII.RealTime.Marked.lorentz_moments
