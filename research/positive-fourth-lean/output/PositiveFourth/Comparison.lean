module

public import PositiveFourth.Expansion
public import PositiveFourth.Limit

/-! Comparison on the positive cone of real Schwartz functions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

variable {ν : CriticalState} {p : NormalizationProbe} {μ : FieldLaw}

/-- A positive envelope on each leg dominates the absolute fourth deficit.
The cutoff proof applies to noncompact smearings, including their tails. -/
theorem abs_fourthDeficit_probeFieldLaw_le (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {f g : Fin 4 → RealTest} (h : ∀ i x, |g i x| ≤ f i x) :
    |fourthDeficit (probeFieldLaw ν p a) g| ≤ fourthDeficit (probeFieldLaw ν p a) f := by
  have hg := hasSum_fourthDeficit_probeFieldLaw ν p ha g
  have hf := hasSum_fourthDeficit_probeFieldLaw ν p ha f
  unfold HasSum at hf hg
  refine le_of_tendsto_of_tendsto hg.abs hf (.of_forall fun s => ?_)
  refine (Finset.abs_sum_le_sum_abs _ s).trans (Finset.sum_le_sum fun z _ => ?_)
  have hd := ν.cutoffFourthDeficit_nonneg p a z
  rw [abs_mul, abs_of_nonneg hd, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i _)) hd

/-- Pass the envelope inequality to the prescribed law using only the
convergence of its second and fourth mixed moments. -/
theorem ProbeMomentsConverge.abs_fourthDeficit_le {a : ℕ → ℝ}
    (hm : ProbeMomentsConverge ν p a μ) (ha : ∀ j, 0 < a j)
    {f g : Fin 4 → RealTest} (h : ∀ i x, |g i x| ≤ f i x) :
    |fourthDeficit μ g| ≤ fourthDeficit μ f :=
  le_of_tendsto_of_tendsto (hm.tendsto_fourthDeficit g).abs (hm.tendsto_fourthDeficit f)
    (.of_forall fun j => abs_fourthDeficit_probeFieldLaw_le ν p (ha j) h)

/-- For nonnegative tests the negative fourth cumulant is monotone. -/
theorem ProbeMomentsConverge.fourthDeficit_mono {a : ℕ → ℝ}
    (hm : ProbeMomentsConverge ν p a μ) (ha : ∀ j, 0 < a j) {g f : RealTest}
    (hg : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x) :
    fourthDeficit μ (fun _ => g) ≤ fourthDeficit μ (fun _ => f) := by
  refine (le_abs_self _).trans (hm.abs_fourthDeficit_le ha ?_)
  exact fun _ x => (abs_of_nonneg (hg x)).le.trans (hgf x)

/-- Strict negativity in the integral convention of the manuscript. -/
def StrictFourth (μ : FieldLaw) : Prop :=
  ∀ f : RealTest, (∀ x, 0 ≤ f x) → f ≠ 0 →
    (∫ ω : TemperedField, (ω f)^4 ∂μ.toMeasure) -
      3 * (∫ ω : TemperedField, (ω f)^2 ∂μ.toMeasure)^2 < 0

/-- The subsequence and the OS law are fixed before the test is introduced.
Only the minorant depends on the test. -/
theorem BubbleScales.strictFourth {N : ℕ → ℕ} (hs : BubbleScales ν N)
    (ht : FourthTangent ν N μ) : StrictFourth μ := by
  intro f hf hne
  obtain ⟨q, hq, hle⟩ := exists_smallWindow_le f hf hne
  have h := (hs.window_pos ht hq).trans_le
    (ht.moments.fourthDeficit_mono ht.tangent.1.1 q.nonnegative hle)
  rw [fourthDeficit_const] at h
  apply sub_neg.mpr
  simpa only [mixedMoment, Fin.prod_const] using sub_pos.mp h

/-- An unconditional common tangent, retaining both the separated witness
of B and the new universal quantifier over the positive cone. -/
theorem CriticalState.exists_strictFourth_tangent (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ ∧ StrictFourth μ := by
  obtain ⟨N, μ, ht, hs⟩ := ν.exists_fourthTangent_with_bubble
  exact ⟨N, μ, ht, hs.strictFourth ht⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
