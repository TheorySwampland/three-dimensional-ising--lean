module

public import StressTensor.IsingIII.FieldIdentity.Window
import NonzeroQFT.EuclideanTranslationTest
import UniqueCFT.Conformal.Domain.Conjugate

/-! # Time translation of a tensor window on a fixed input -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)

def timeShift (t : ℝ) (f : ComplexWindow) : ComplexWindow :=
  fun k => (f k).compSubConstCLM ℂ (t • Diamond.time)

theorem timeShift_zero (f : ComplexWindow) : timeShift 0 f = f := by
  funext k
  ext x
  rw [timeShift, SchwartzMap.compSubConstCLM_apply, zero_smul, sub_zero]

theorem timeShift_compact {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k)) (t : ℝ)
    (k : Index) : HasCompactSupport ⇑(timeShift t f k) :=
  (hf k).comp_homeomorph (Homeomorph.subRight (t • Diamond.time))

theorem timeShift_conjugate (t : ℝ) (f : ComplexWindow) :
    timeShift t (conjugateWindow f) = conjugateWindow (timeShift t f) := by
  funext k
  ext x
  rfl

/-- Shifting the test and then moving the result makes sense for an
arbitrary input on the given joint domain. -/
def moved (J : JointField 2 (GNS.space R) Λ) (S : JointField.TensorLabel 2 Λ)
    (f : ComplexWindow) (x : J.domain) (t : ℝ) : GNS.space R :=
  (evolution R).U t (smearOp J S (timeShift (-t) f) x)

theorem moved_zero (f : ComplexWindow) (x : J.domain) :
    moved J S f x 0 = smearOp J S f x := by
  unfold moved
  rw [neg_zero, timeShift_zero, (evolution R).zero, one_apply_eq_self]

theorem moved_continuous (hr : J.IsRegular) (f : ComplexWindow) (x : J.domain) :
    Continuous (moved J S f x) := by
  have he (t : ℝ) : smearOp J S (timeShift (-t) f) x =
      ∑ k : Index, (J.act (S k.1 k.2) (timeShift (-t) f k) x).val :=
    smearOp_apply _ x
  have hc : Continuous (fun t : ℝ => smearOp J S (timeShift (-t) f) x) := by
    simp_rw [he]
    refine continuous_finsetSum _ fun k _ => ?_
    have ht : Continuous (fun t : ℝ => timeShift (-t) f k) :=
      (continuous_schwartz_shift (f k)).comp (continuous_id.neg.smul continuous_const)
    exact (hr.continuous (S k.1 k.2) x).comp ht
  have hh := (Diamond.Domain.orbit_joint (evolution R)).comp (continuous_id.prodMk hc)
  unfold moved
  exact hh

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

theorem original_timeShift (f : ComplexWindow) (t : ℝ) (x : (D.joint M).domain) :
    (evolution R).U t (smearOp (D.joint M) stressLabel f x) =
      smearOp (D.joint M) stressLabel (timeShift t f)
        ⟨(evolution R).U t x.val, Average.time_smooth (U := evolution R) x.property t⟩ := by
  erw [smearOp_apply, smearOp_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ =>
    D.joint_translation M (some k) (f k) (t • Diamond.time) x

end StressTensor.IsingIII.FieldIdentity
