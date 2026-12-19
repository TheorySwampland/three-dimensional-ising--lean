module

public import StressTensor.IsingIII.Generation.Anchor.Decode
public import StressTensor.IsingIII.Generation.Anchor.Translate
public import StressTensor.IsingIII.Generation.Anchor.Weak

/-! Recover the product of two separately truncated magnetic windows
from bounded Borel functions of the three pair products. A translated
copy of the first window supplies the third reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Entropy.Planar
open scoped InnerProductSpace Topology ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {P : GNS.space R →L[ℂ] GNS.space R}

/-- Bounded Borel calculus for the three real pair multipliers, allowing
any almost everywhere equal bounded representative on the plane. -/
def CommutesTriple (P : GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∀ u v w, EvenPair.Separated u v → EvenPair.Separated u w → EvenPair.Separated v w →
    ∀ F : ℝ × ℝ × ℝ → ℝ, Measurable F → (∃ b : ℝ, ∀ t, |F t| ≤ b) →
    ∀ (f : TemperedField → ℝ) (hf : RecordBound (Probe.law μ p).toMeasure Coupling.globalGerm f),
      (f =ᵐ[(Probe.law μ p).toMeasure] fun ω =>
        F (Plane.Profile.standard.limit hμ u ω * Plane.Profile.standard.limit hμ v ω,
           Plane.Profile.standard.limit hμ u ω * Plane.Profile.standard.limit hμ w ω,
           Plane.Profile.standard.limit hμ v ω * Plane.Profile.standard.limit hμ w ω)) →
        Commute ((M.identification hμ).conjStarAlgEquiv P) hf.op

theorem weighted (h : CommutesTriple M hμ P) {u v w : Plane.trials}
    (huv : EvenPair.Separated u v) (huw : EvenPair.Separated u w) (hvw : EvenPair.Separated v w)
    (n m l : ℕ) :
    Commute ((M.identification hμ).conjStarAlgEquiv P)
      ((window hμ u n).op * (window hμ v m).op * square hμ w l) := by
  unfold square
  rw [RecordBound.op_mul, RecordBound.op_mul, RecordBound.op_mul]
  let b := ((window hμ u n).mul (window hμ v m)).mul
    ((window hμ w l).mul (window hμ w l))
  refine h u v w huv huw hvw (decode n m l) (measurable_decode n m l)
    ⟨_, decode_bound n m l⟩ _ b ?_
  exact Eventually.of_forall fun ω => (decode_products n m l
    (Plane.Profile.standard.limit hμ u ω) (Plane.Profile.standard.limit hμ v ω)
    (Plane.Profile.standard.limit hμ w ω)).symm

private theorem pair_mem (u v : Plane.trials) (n m : ℕ) :
    (window hμ u n).op * (window hμ v m).op ∈
      readings Coupling.globalGerm Coupling.globalGerm (Probe.law μ p).toMeasure := by
  rw [RecordBound.op_mul]
  let b := (window hμ u n).mul (window hμ v m)
  exact ⟨_, b, b.measurable, rfl⟩

theorem plane_product (h : CommutesTriple M hμ P) {u v : Plane.trials}
    (huv : EvenPair.Separated u v) (n m : ℕ) :
    Commute ((M.identification hμ).conjStarAlgEquiv P) ((window hμ u n).op * (window hμ v m).op) := by
  by_cases hz : (window hμ u n).op (vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) = 0
  · have hU := zero_of_vacuum ⟨_, window hμ u n, (window hμ u n).measurable, rfl⟩ hz
    rw [hU, zero_mul]
    exact Commute.zero_right _
  refine remove_weight (Z := fun r => square hμ (Plane.moveTrial (PlanePair.far r) u) n)
    (pair_mem hμ u v n m) (fun r => pair_mem hμ (Plane.moveTrial (PlanePair.far r) u)
      (Plane.moveTrial (PlanePair.far r) u) n n) hz (far_square M hμ u n) ?_
  filter_upwards [PlanePair.far_separated u u, PlanePair.far_separated v u] with r hu hv
  exact weighted M hμ h huv hu hv n m n

/-- No nondegeneracy or self-adjointness hypothesis on the commuting
operator is needed once the triple Borel calculus is available. -/
theorem of_borel (h : CommutesTriple M hμ P) : PlanePair.CommutesSeparated M hμ P := by
  intro u v huv n m
  have hc := (plane_product M hμ h huv n m).map (M.identification hμ).conjStarAlgEquiv.symm
  rw [StarAlgEquiv.symm_apply_apply, map_mul] at hc
  exact hc

end StressTensor.IsingIII.Generation.Anchor
end
