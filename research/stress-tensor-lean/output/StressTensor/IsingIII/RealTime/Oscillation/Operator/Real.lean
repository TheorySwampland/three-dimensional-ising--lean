module

public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Test

/-! Real windows have the same Schwartz cost in the complex operator map.
Conjugating a complex window likewise preserves the chosen seminorm. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}

theorem complexify_seminorm (k n : ℕ) (f : 𝓢(Point 2, ℝ)) :
    SchwartzMap.seminorm ℝ k n (complexify f) = SchwartzMap.seminorm ℝ k n f := by
  have he (x : Point 2) :
      ‖iteratedFDeriv ℝ n (complexify f) x‖ = ‖iteratedFDeriv ℝ n f x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f.smooth n).contDiffAt le_rfl
  rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]
  simp_rw [he]

theorem conjugate_seminorm (k n : ℕ) (f : 𝓢(Point 2, ℂ)) :
    SchwartzMap.seminorm ℝ k n (conjugate f) = SchwartzMap.seminorm ℝ k n f := by
  have he (x : Point 2) :
      ‖iteratedFDeriv ℝ n (conjugate f) x‖ = ‖iteratedFDeriv ℝ n f x‖ :=
    Complex.conjLIE.norm_iteratedFDeriv_comp_left f x n
  rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]
  simp_rw [he]

theorem testSize_complexify (N : ℕ) (f : 𝓢(Point 2, ℝ)) :
    testSize N (complexify f) = testSize N f := by
  unfold testSize
  apply le_antisymm
  · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
    exact (complexify_seminorm i.1 i.2 f).trans_le
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Point 2) ℝ) (x := f) hi)
  · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
    exact (complexify_seminorm i.1 i.2 f).symm.trans_le
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Point 2) ℂ) (x := complexify f) hi)

theorem testSize_conjugate (N : ℕ) (f : 𝓢(Point 2, ℂ)) :
    testSize N (conjugate f) = testSize N f := by
  unfold testSize
  apply le_antisymm
  · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
    exact (conjugate_seminorm i.1 i.2 f).trans_le
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Point 2) ℂ) (x := f) hi)
  · refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
    exact (conjugate_seminorm i.1 i.2 f).symm.trans_le
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Point 2) ℂ) (x := conjugate f) hi)

variable (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)

theorem operator_real_bound (f : 𝓢(Point 2, ℝ)) (N : ℕ) (z : E) :
    ‖operator hU i l A ha hb (complexify f) z‖ ≤
      decayCost N * testSize N f * K / Schur.gap i l ^ N * ‖Band.proj U l z‖ := by
  rw [← testSize_complexify]
  exact operator_bound hU i l A ha hb _ N z

end StressTensor.IsingIII.RealTime.Oscillation
end
