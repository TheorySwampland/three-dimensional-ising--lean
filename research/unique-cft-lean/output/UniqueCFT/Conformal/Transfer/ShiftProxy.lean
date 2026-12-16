module

public import UniqueCFT.Lattice.Transfer.SingleProxy
public import UniqueCFT.Conformal.Spectrum.Actual
import UniqueCFT.Field.Coupling.ShiftLp
import Mathlib.Tactic.Linarith

/-! Moving the entire plane strictly above a local ball yields admissible
upper-exterior tests, including every receiving vector of the OS map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Set Entropy.Kosaki Coupling
open UniqueCFT.Transfer (farAbove)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {R : WightmanFamily 2}
    (z : ℂ) {t h : ℝ}

theorem shifted_subset (hh : 0 < h) (_ht : 7*h < t) :
    (fun x => x + timeShiftVec 2 t) '' thickening (t - 7*h) (planeLift '' univ) ⊆
      farAbove z h := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,_,rfl⟩,he⟩ := mem_thickening_iff.mp hx
  have hx' : |x 0| < t - 7*h := by
    simpa [planeLift,Real.dist_eq] using (dist_le_pi_dist x (planeLift y) 0).trans_lt he
  have hp : 7*h < (x + timeShiftVec 2 t) 0 := by
    rw [Pi.add_apply, timeVec_zero]
    linarith only [(abs_lt.mp hx').1]
  refine ⟨by linarith only [hh,hp],?_⟩
  apply le_trans _ (dist_le_pi_dist _ _ 0)
  simpa [planeLift,Real.dist_eq] using hp.le.trans (le_abs_self _)

theorem shift_far_real (hh : 0 < h) (ht : 7*h < t)
    {b : Lp ℝ 2 μ.toMeasure} (hb : b ∈ lpMeas ℝ ℝ globalGerm 2 μ.toMeasure) :
    shiftLp hμ (timeShiftVec 2 t) b ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure := by
  have hv := (localGerm_le_planeGerm univ).trans
    (planeGerm_le_localField univ (sub_pos.mpr ht))
  exact lpMeas_mono _ (localField_mono (shifted_subset z hh ht))
    (shiftLp_local hμ _ (lpMeas_mono _ hv hb))

theorem shift_far (hh : 0 < h) (ht : 7*h < t)
    {b : Lp ℂ 2 μ.toMeasure} (hb : b ∈ lpMeas ℂ ℂ globalGerm 2 μ.toMeasure) :
    sampleShift hμ t b ∈ lpMeas ℂ ℂ (localField (farAbove z h)) 2 μ.toMeasure := by
  rw [← complexVector_parts b, map_add, map_smul, sampleShift, complexVector_comp, complexVector_comp]
  exact Submodule.add_mem _ (complexVector_mem (shift_far_real hμ z hh ht (realPart_mem hb)))
    (Submodule.smul_mem _ _ (complexVector_mem (shift_far_real hμ z hh ht (imagPart_mem hb))))

theorem receiving_far (hR : IsWightmanReconstruction μ R) (hh : 0 < h) (ht : 7*h < t)
    (x : GNS.space R) :
    receiving hμ hR t x ∈ lpMeas ℂ ℂ (localField (farAbove z h)) 2 μ.toMeasure :=
  shift_far hμ z hh ht (identification hμ hR x).property

end UniqueCFT.StripWindow.Interior
end
