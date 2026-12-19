module

public import StressTensor.IsingIII.Generation.Multiplier.Record
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Two integrable matrix densities with equal integrals on a record
give the same integral against any bounded reading of that record.
This passes from event commutation to general real multipliers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Multiplier

open MeasureTheory Filter Set UniqueCFT.Entropy.Planar
open scoped InnerProductSpace

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ}

theorem weighted_integral [IsFiniteMeasure μ] (hn : n ≤ m₀)
    (hf : AEStronglyMeasurable[n] f μ) {u v : α → ℂ} (hu : Integrable u μ)
    (hv : Integrable v μ) (hfu : Integrable (f • u) μ) (hfv : Integrable (f • v) μ)
    (he : ∀ s, MeasurableSet[n] s → ∫ w in s, u w ∂μ = ∫ w in s, v w ∂μ) :
    ∫ w, (f • u) w ∂μ = ∫ w, (f • v) w ∂μ := by
  have hc : μ[u | n] =ᵐ[μ] μ[v | n] :=
    ae_eq_condExp_of_forall_setIntegral_eq hn hv (fun _ _ _ => integrable_condExp.integrableOn)
      (fun s hs _ => (setIntegral_condExp hn hu hs).trans (he s hs))
      stronglyMeasurable_condExp.aestronglyMeasurable
  rw [← integral_condExp (f := f • u) hn, ← integral_condExp (f := f • v) hn]
  apply integral_congr_ae
  exact (condExp_smul_of_aestronglyMeasurable_left hf hfu hu).trans
    (((EventuallyEq.rfl (f := f)).smul hc).trans
      (condExp_smul_of_aestronglyMeasurable_left hf hfv hv).symm)

def pairing (x y : Space m μ) (w : α) : ℂ := ⟪x.val w, y.val w⟫_ℂ

theorem pairing_integrable (x y : Space m μ) : Integrable (pairing x y) μ :=
  MeasureTheory.L2.integrable_inner (𝕜 := ℂ) x.val y.val

variable [Fact (m ≤ m₀)] {P : Space m μ →L[ℂ] Space m μ}

theorem op_pairing (hf : RecordBound μ m f) (x y : Space m μ) :
    pairing x (hf.op y) =ᵐ[μ] f • pairing x y := by
  filter_upwards [hf.op_ae y] with w hw
  change ⟪x.val w, (hf.op y).val w⟫_ℂ = f w • ⟪x.val w, y.val w⟫_ℂ
  rw [hw, Complex.real_smul, RCLike.inner_apply, RCLike.inner_apply, mul_assoc]

theorem event_inner {s : Set α} (hs : MeasurableSet[m] s) (x y : Space m μ) :
    ⟪x, (RecordBound.indicator_one (μ := μ) hs).op y⟫_ℂ = ∫ w in s, pairing x y w ∂μ := by
  rw [← integral_indicator ((Fact.out : m ≤ m₀) _ hs)]
  change (∫ w, pairing x ((RecordBound.indicator_one (μ := μ) hs).op y) w ∂μ) = _
  apply integral_congr_ae
  refine (op_pairing (RecordBound.indicator_one hs) x y).trans ?_
  filter_upwards with w
  rw [Pi.smul_apply']
  by_cases h : w ∈ s <;> simp [h]

/-- All real bounded multipliers adapted to the invariant record commute
with the original operator. -/
theorem commute_of_adapted [IsFiniteMeasure μ] (hp : IsSelfAdjoint P)
    (hf : RecordBound μ m f) (hm : AEStronglyMeasurable[record P hp] f μ) :
    Commute P hf.op := by
  have hsP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp).apply_clm
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, P (hf.op y)⟫_ℂ = ⟪x, hf.op (P y)⟫_ℂ
  rw [← hsP]
  change (∫ w, pairing (P x) (hf.op y) w ∂μ) = ∫ w, pairing x (hf.op (P y)) w ∂μ
  refine (integral_congr_ae (op_pairing hf (P x) y)).trans
    (Eq.trans ?_ (integral_congr_ae (op_pairing hf x (P y))).symm)
  apply weighted_integral ((record_le hp).trans (Fact.out : m ≤ m₀)) hm
    (pairing_integrable (P x) y) (pairing_integrable x (P y))
    ((pairing_integrable _ _).congr (op_pairing hf (P x) y))
    ((pairing_integrable _ _).congr (op_pairing hf x (P y)))
  intro s hs
  have hc := hs.2.commute hp hs.1
  rw [← event_inner hs.1, ← event_inner hs.1, hsP, ← mul_apply_eq_comp P,
    hc.eq, mul_apply_eq_comp]

end StressTensor.IsingIII.Generation.Multiplier
end
