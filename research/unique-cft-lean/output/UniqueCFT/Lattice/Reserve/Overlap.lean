module

public import UniqueCFT.Entropy.Transfer.GermOverlap
public import UniqueCFT.Lattice.PlaneTrace.Pair
import UniqueCFT.Field.Parity

/-!
# Detecting a planar germ by magnetic measurements

The fixed test is centered by spin symmetry. The tests approaching the
plane need only a uniform second moment and a uniform positive pairing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem test_memLp (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) :
    MemLp (fun ω : TemperedField => ω f) 2 μ.toMeasure :=
  (memLp_two_iff_integrable_sq (continuous_eval_const f).measurable.aestronglyMeasurable).mpr
    (PlaneRemoval.square_integrable hμ f)

theorem localGerm_nontrivial_of_test (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U : Set ℂ} (hU : Bornology.IsBounded U) (g : RealTest)
    {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (h : ∀ j, ∃ f : RealTest, HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ germNeighborhood U j ∧
      PlaneRemoval.second μ f ≤ C ∧ d ≤ PlaneTrace.joint μ g f) :
    ∃ A : Set TemperedField, MeasurableSet[localGerm U] A ∧
      μ.toMeasure A ≠ 0 ∧ μ.toMeasure Aᶜ ≠ 0 := by
  let Y := (test_memLp hμ g).toLp _
  have hy : Y =ᵐ[μ.toMeasure] (fun ω => ω g) := MemLp.coeFn_toLp _
  have hY : ∫ ω, Y ω ∂μ.toMeasure = 0 := by
    rw [integral_congr_ae hy]
    simpa only [mixedMoment, Fin.prod_univ_one] using
      (spin_flip_of_scaling_limit hμ).odd_moment (by decide : Odd 1) (fun _ => g)
  refine localGerm_nontrivial_of_overlap hU Y hY (Real.sqrt_pos.mpr hC) hd ?_
  intro j
  obtain ⟨f, hf, hs, hb, hp⟩ := h j
  let X := (test_memLp hμ f).toLp _
  have hx : X =ᵐ[μ.toMeasure] (fun ω => ω f) := MemLp.coeFn_toLp _
  refine ⟨X, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((measurable_eval hf hs).stronglyMeasurable.aestronglyMeasurable.congr hx.symm), ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards [hx] with ω he
    rw [Real.inner_apply, he, sq]
  · rw [L2.inner_def]
    refine hp.trans_eq (integral_congr_ae ?_)
    filter_upwards [hx, hy] with ω he he'
    rw [Real.inner_apply, he, he', mul_comm]

end UniqueCFT.Coupling

end
