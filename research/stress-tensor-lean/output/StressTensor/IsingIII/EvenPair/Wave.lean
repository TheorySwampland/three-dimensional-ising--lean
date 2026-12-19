module

public import StressTensor.IsingIII.EvenPair.Basic
public import StressTensor.IsingIII.RealTime.Transfer

/-! Pairing a bulk reading with a translated copy of the original plane.
For an initial-plane vector this is precisely the time heat semigroup. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open RealTime

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)

def wave (t : ℝ) : Lp ℂ 2 (Probe.law μ p).toMeasure →L[ℂ] GNS.space R :=
  ContinuousLinearMap.adjoint (M.receiveIso hμ t).toContinuousLinearMap

variable {t : ℝ} {W V : Lp ℂ 2 (Probe.law μ p).toMeasure}

theorem wave_inner (t : ℝ) (x : GNS.space R) (W : Lp ℂ 2 (Probe.law μ p).toMeasure) :
    ⟪x, wave M hμ t W⟫_ℂ = ⟪M.receiveIso hμ t x, W⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem wave_norm_le (t : ℝ) (W : Lp ℂ 2 (Probe.law μ p).toMeasure) :
    ‖wave M hμ t W‖ ≤ ‖W‖ := by
  refine ((wave M hμ t).le_opNorm W).trans ?_
  rw [wave, ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (M.receiveIso hμ t).norm_toContinuousLinearMap_le

theorem wave_plane (ht : 0 ≤ t) (x : GNS.space R) :
    wave M hμ t (M.identification hμ x).val = (timeHeat R).T t x := by
  apply ext_inner_left ℂ
  intro y
  rw [wave_inner, ← (Wick.sampleShift hμ (-t)).inner_map_map, shift_receive,
    neg_add_cancel, M.receiveIso_apply, shift_zero, ← (M.identification hμ).inner_map_map y,
    ← project_receive_neg M hμ ht, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

theorem wave_vacuum (ht : 0 ≤ t) :
    wave M hμ t (Entropy.Planar.vacuum Coupling.globalGerm (Probe.law μ p).toMeasure).val =
      GNS.vacuum R := by
  rw [← M.identification_vacuum hμ, wave_plane M hμ ht, heat_vacuum R Diamond.time time_future ht]

/-- Equality against readings strictly above the translated plane suffices. -/
theorem wave_eq (h : ∀ b ∈ record (Probe.law μ p) (above t), ⟪W,b⟫_ℂ = ⟪V,b⟫_ℂ) :
    wave M hμ t W = wave M hμ t V := by
  apply ext_inner_left ℂ
  intro y
  rw [wave_inner, wave_inner, ← inner_conj_symm, h _ (receive_above M hμ t y), inner_conj_symm]

#check @wave
#print axioms wave
#check @wave_inner
#print axioms wave_inner
#check @wave_norm_le
#print axioms wave_norm_le
#check @wave_plane
#print axioms wave_plane
#check @wave_vacuum
#print axioms wave_vacuum
#check @wave_eq
#print axioms wave_eq

end StressTensor.IsingIII.EvenPair
end
