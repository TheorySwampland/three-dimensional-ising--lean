module

public import UniqueCFT.Conformal.Magnetic.HeatTranslation
public import UniqueCFT.Entropy.Transfer.GermClosure
public import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! Bounded records in bounded planar windows are total in the
magnetic vacuum Hilbert space. The exhaustion is over the windows,
with no countability assumption on the sample space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Metric Coupling Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem plane_total_of_bounded (L : Lp ℂ 2 μ.toMeasure →L[ℂ] ℂ)
    (h : ∀ (j : ℕ) (x : Lp ℂ 2 μ.toMeasure),
      x ∈ lpMeas ℂ ℂ (localGerm (closedBall 0 j)) 2 μ.toMeasure →
      (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, ‖x ω‖ ≤ C) → L x = 0)
    (x : Lp ℂ 2 μ.toMeasure) (hx : x ∈ plane μ) : L x = 0 := by
  let D := (L.restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL 2 μ.toMeasure)
  let K := LinearMap.ker D.toLinearMap
  have hc : IsClosed (K : Set (Lp ℝ 2 μ.toMeasure)) := ContinuousLinearMap.isClosed_ker _
  have hr : lpMeas ℝ ℝ globalGerm 2 μ.toMeasure ≤ K := by
    rw [globalGerm, lp_localGerm]
    apply Submodule.topologicalClosure_minimal _ _ hc
    refine iSup_le fun j => ?_
    rw [univ_inter]
    intro v hv
    have hm := localGerm_le (closedBall 0 (j : ℝ))
    refine Lp.induction_stronglyMeasurable hm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun u => u ∈ K) ?_ ?_ ?_ v (mem_lpMeas_iff_aestronglyMeasurable.mp hv)
    · intro c s hs hs'
      let w := indicatorConstLp 2 (hm s hs) hs'.ne c
      change L (complexVector w) = 0
      refine h j _ (complexVector_mem (mem_lpMeas_indicatorConstLp hm hs _)) ⟨‖c‖, ?_⟩
      have hw : w =ᵐ[μ.toMeasure] s.indicator (fun _ => c) := indicatorConstLp_coeFn
      filter_upwards [Complex.ofRealCLM.coeFn_compLp w, hw] with ω h₁ h₂
      simp only [complexVector, h₁, h₂, Complex.ofRealCLM_apply, Complex.norm_real]
      by_cases hω : ω ∈ s <;> simp [hω]
    · intro _ _ _ _ _ _ _ hu hw
      exact K.add_mem hu hw
    · exact hc.preimage continuous_subtypeVal
  have h₁ : L (complexVector (realPart x)) = 0 := hr (realPart_mem hx)
  have h₂ : L (complexVector (imagPart x)) = 0 := hr (imagPart_mem hx)
  rw [← complexVector_parts x, map_add, map_smul, h₁, h₂, smul_zero, zero_add]

theorem local_record_total (L : space R →L[ℂ] ℂ)
    (h : ∀ (j : ℕ) (y : space R),
      (identification hμ hR y).val ∈ lpMeas ℂ ℂ (localGerm (closedBall 0 j)) 2 μ.toMeasure →
      (∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, ‖(identification hμ hR y).val ω‖ ≤ C) → L y = 0)
    (x : space R) : L x = 0 := by
  let J := identification hμ hR
  let P := (plane μ).orthogonalProjectionOnto
  let T := (L.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp P
  have he : T (J x).val = L x := by
    change L (J.symm (P (J x).val)) = L x
    rw [show P (J x).val = J x from project_self (J x),
      LinearIsometryEquiv.symm_apply_apply]
  rw [← he]
  refine plane_total_of_bounded T ?_ (J x).val (J x).property
  intro j y hy hb
  have hg : y ∈ plane μ := complex_lpMeas_le (lpMeas_mono _ (localGerm_le_globalGerm _)) hy
  have hh : (identification hμ hR (J.symm (P y))).val = y := by
    change (J (J.symm (P y))).val = y
    rw [LinearIsometryEquiv.apply_symm_apply, show P y = ⟨y,hg⟩ from
      project_self (⟨y,hg⟩ : plane μ)]
  exact h j (J.symm (P y)) (by rwa [hh]) (by rwa [hh])

end UniqueCFT.GNS.Spectrum.Wick
end
