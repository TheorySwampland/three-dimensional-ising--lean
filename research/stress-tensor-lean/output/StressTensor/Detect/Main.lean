module

public import StressTensor.Detect.Frame

/-! Detection of every nonzero sphere state by separated folded probes
on either open side of the sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem continuous_rad : Continuous (radius : Point 2 → ℝ) := by
  unfold radius
  fun_prop

/-- A nonzero sphere vector is detected by a finite folded word in
the open unit ball, entirely in the positive chamber. -/
theorem detect_inside (hμ : IsSubsequentialScalingLimit ν p a μ)
    {x : Space μ} (hn : x ≠ 0) :
    ∃ (n : ℕ) (c : Fin n → Fin 4) (f : Fin n → RealTest),
      (∀ i, Probe (f i)) ∧ (∀ i, tsupport ⇑(f i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0 := by
  refine Detect.of_local hμ (U := inside 1) (isOpen_lt continuous_rad continuous_const)
    ?_ x.property.1 (fun h => hn (Subtype.ext h))
  intro g w hw
  simpa only [inside, Set.mem_ofPred_eq, act_radius] using hw

/-- The same assertion on the open exterior, with the same sphere
state and no change of field normalization. -/
theorem detect_outside (hμ : IsSubsequentialScalingLimit ν p a μ)
    {x : Space μ} (hn : x ≠ 0) :
    ∃ (n : ℕ) (c : Fin n → Fin 4) (f : Fin n → RealTest),
      (∀ i, Probe (f i)) ∧ (∀ i, tsupport ⇑(f i) ⊆ outside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0 := by
  refine Detect.of_local hμ (U := outside 1) (isOpen_lt continuous_const continuous_rad)
    ?_ x.property.2 (fun h => hn (Subtype.ext h))
  intro g w hw
  simpa only [outside, Set.mem_ofPred_eq, act_radius] using hw

end StressTensor.Cone
end
