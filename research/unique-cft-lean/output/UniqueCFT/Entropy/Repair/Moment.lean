module

public import UniqueCFT.Entropy.Repair.Pair
public import UniqueCFT.Geometry.LoopObservation

/-! Measurability and fixed-mesh test bounds for every circular
reference reading, including the otherwise uncontrolled normal moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Geometry Real MeasureTheory Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset Site → ℝ}
  {M : ℝ} {N s u β φ : Ω → ℝ}

theorem measurable_density (h : StripEntropy S M) (hs : Measurable s)
    (hu : Measurable u) (hb : Measurable β) (hφ : Measurable φ) :
    Measurable (fun x => density S (s x) (u x) (β x) (φ x)) := by
  have hr : Measurable (fun x => rise (s x) (φ x)) :=
    hs.mul (measurable_const.sub (measurable_cos.comp hφ))
  have hz := (measurable_point hs hb hr).neg
  exact ((rootMean_antitone h.submod h.site).measurable.comp hs).sub
    (TwoSided.measurable_pressure S (measurable_joint hs hb hu hb) hz)

theorem density_bound (hm : SiteBound S M) (s u β φ : ℝ) :
    |density S s u β φ| ≤ M + M :=
  (abs_sub _ _).trans (add_le_add (rootMean_abs_le hm _) (TwoSided.pressure_bound hm _ _))

theorem observed_moment (h : StripEntropy S M) (hn : Observed μ N) (hs : Observed μ s)
    (hu : Measurable u) (hb : Observed μ β) (hp : ∀ x, 0 ≤ β x)
    {k : ℝ → ℝ} (hk : Measurable k) (hk' : ∀ t, |k t| ≤ 1) :
    Observed μ (fun x => moment S (N x) (s x) (u x) (β x) k) := by
  have h₁ : Measurable (fun p : Ω × ℝ => N p.1 * s p.1) :=
    (hn.measurable.mul hs.measurable).comp measurable_fst
  have h₂ : Measurable (fun p : Ω × ℝ => N p.1 * u p.1) :=
    (hn.measurable.mul hu).comp measurable_fst
  have hw : Observed μ (fun x => ∫ φ in Ioc 0 (β x / 2),
      k φ * density S (N x * s x) (N x * u x) (β x) φ) := by
    apply hb.half.window
    · exact (hk.comp measurable_snd).mul
        (measurable_density h h₁ h₂ (hb.measurable.comp measurable_fst) measurable_snd)
    have hm : 0 ≤ M := (abs_nonneg _).trans (h.site 0 ∅)
    refine ⟨M+M, add_nonneg hm hm, Eventually.of_forall fun x φ => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hk' φ)).trans (density_bound h.site _ _ _ _)
  apply (((hn.mul hn).mul hs).mul hw).congr
  intro x
  rw [moment, intervalIntegral.integral_of_le (div_nonneg (hp x) two_pos.le), sq]

theorem observed_normal (h : StripEntropy S M) (hn : Observed μ N) (hs : Observed μ s)
    (hu : Observed μ u) (hb : Observed μ β) (hp : ∀ x, 0 ≤ β x) :
    Observed μ (fun x => normalDifference S (N x) (s x) (u x) (β x)) :=
  (observed_moment h hn hs hu.measurable hb hp measurable_cos abs_cos_le_one).sub
    (observed_moment h hn hu hs.measurable hb hp measurable_cos abs_cos_le_one)

end UniqueCFT.Entropy.Sweep.Shoulder
end
