module

public import StressTensor.IsingIII.FieldIdentity.Uniqueness
public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Transfer

/-! # Comparing local charge commutators on two joint domains -/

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
    {Λ : Type} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {O : Set (Point 2)}

open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (variation variation_apply magnetic_paired word_append)
variable {σ : Λ}

/-- The same nine-term operator, valued in the invariant domain so
that the two orders of a magnetic commutator both make sense. -/
def charge (J : JointField 2 (GNS.space R) Λ) (S : JointField.TensorLabel 2 Λ)
    (f : ComplexWindow) : Module.End ℂ J.domain :=
  ∑ k : Index, J.act (S k.1 k.2) (f k)

theorem charge_value (f : ComplexWindow) (x : J.domain) :
    (charge J S f x).val = smearOp J S f x := by
  rw [charge, LinearMap.sum_apply, Submodule.coe_sum]
  exact (smearOp_apply (J := J) (S := S) f x).symm

def magneticResponse (J : JointField 2 (GNS.space R) Λ) (σ : Λ)
    (S : JointField.TensorLabel 2 Λ) (f : ComplexWindow) (v : List RealTest) : GNS.space R :=
  (variation (charge J S f) (J.word (magneticWord σ v)) J.vacuum).val

theorem response_pair (hr : J.IsRegular) (hm : Magnetic J σ) (S : JointField.TensorLabel 2 Λ)
    (f : ComplexWindow) (u v : List RealTest) :
    ⟪GNS.vector R u, magneticResponse J σ S f v⟫_ℂ =
      Complex.I * (⟪GNS.vector R u, smearOp J S f (J.word (magneticWord σ v) J.vacuum)⟫_ℂ -
        ⟪GNS.vector R (v.reverse ++ u), smearOp J S f J.vacuum⟫_ℂ) := by
  have he : ⟪GNS.vector R u, (J.word (magneticWord σ v) (charge J S f J.vacuum)).val⟫_ℂ =
      ⟪GNS.vector R (v.reverse ++ u), (charge J S f J.vacuum).val⟫_ℂ := by
    rw [← hm.2 u, ← hm.2 (v.reverse ++ u)]
    simp only [JointField.vector, magneticWord, List.map_append, word_append]
    exact magnetic_paired hr hm.1 v _ _
  rw [magneticResponse, variation_apply, inner_smul_right, inner_sub_right, he,
    charge_value, charge_value]

/-- Identical magnetic words allow the two products of a commutator
to be compared even when their invariant domains differ. -/
theorem response_ratio (s : Candidate J S) (hm : Magnetic J σ) {r : ℝ}
    (hr : Detects h s.points (bT D M) (r : ℂ)) {f : ComplexWindow}
    (hf : ∀ k, HasCompactSupport ⇑(f k)) (v : List RealTest) :
    magneticResponse J σ S f v =
      (r : ℂ) • magneticResponse (D.joint M) none stressLabel f v := by
  apply ext_inner_left ℂ
  refine (Wick.total_words R).induction
    (P := fun x => ⟪x, magneticResponse J σ S f v⟫_ℂ =
      ⟪x, (r : ℂ) • magneticResponse (D.joint M) none stressLabel f v⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    ?_ (by rw [inner_zero_left, inner_zero_left])
    (fun _ _ ha hb => by rw [inner_add_left, inner_add_left, ha, hb])
    (fun _ _ ha => by rw [inner_smul_left, inner_smul_left, ha])
  intro u
  have hv : (J.word (magneticWord σ v) J.vacuum).val =
      ((D.joint M).word (magneticWord none v) (D.joint M).vacuum).val :=
    (hm.2 v).trans ((D.scalar_magnetic M).2 v).symm
  rw [response_pair s.regular hm, inner_smul_right,
    response_pair (D.joint_regular M) (D.scalar_magnetic M),
    s.matrix_element D M hr hf _ _ _ hv,
    s.matrix_element D M hr hf _ _ (D.joint M).vacuum s.vacuum,
    ← mul_sub, mul_left_comm]

end StressTensor.IsingIII.FieldIdentity
