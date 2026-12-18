module

public import StressTensor.Color.Fubini

/-! Integrating a family of separated point insertions one slot at a
time. The new bounded reading stays local outside every remaining ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Shear.Element

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {n : ℕ} {W : TemperedField → ℝ} {f : Fin n → RealTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {u : Space μ}

theorem fixed_equality (hu : Mode hs Δ u) (hb : Reads (point hμ hs u))
    (hρ : 0 < ρ) (hc : ∀ i, HasCompactSupport ⇑(f i)) (hd : Spaced f ρ)
    (hw : BoundedReading μ W) (hl : ExteriorAt μ W f ρ) :
    (∫ ω, W ω * ∏ i, ω (f i) ∂μ.toMeasure) =
      ∫ z : Config 2 n, (∏ i, f i (z i)) *
        ∫ ω, W ω * ∏ i, point hμ hs u (z i) ρ ω ∂μ.toMeasure := by
  induction n generalizing W with
  | zero =>
    have hm : (volume : Measure (Config 2 0)) Set.univ = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure (Point 2)))
    simp [measureReal_def, hm]
  | succ n ih =>
    rw [split_volume (fixed_integrable hμ hs hu hw ρ hc)]
    let g (i : Fin n) := f i.succ
    let G (ω : TemperedField) := W ω * ∏ i, ω (g i)
    have h := hb hρ (hc 0) G (hw.with_tests hμ g) (hl.tail_tests hρ hc hd)
    refine Eq.trans ?_ (h.trans ?_)
    · apply integral_congr_ae
      filter_upwards with ω
      rw [Fin.prod_univ_succ]
      change W ω * (ω (f 0) * ∏ i, ω (g i)) = (W ω * ∏ i, ω (g i)) * ω (f 0)
      rw [mul_assoc, mul_comm (ω (f 0))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases hz : f 0 z = 0
    · simp only [hz, zero_mul, integral_zero]
    let X := point hμ hs u z ρ
    have hz' := subset_tsupport ⇑(f 0) hz
    have hX : BoundedReading μ (fun ω => X ω) := bounded_reading (point_bounded hμ hs hu z ρ)
    have he := ih (f := g) (fun i => hc i.succ) hd.tail (hw.mul hX)
      (hl.insert hd hz' (point_inside hμ hs u z hρ))
    have ht : (∫ ω, G ω * point hμ hs u z ρ ω ∂μ.toMeasure) =
        ∫ w : Config 2 n, (∏ i, g i (w i)) *
          ∫ ω, (W ω * X ω) * ∏ i, point hμ hs u (w i) ρ ω ∂μ.toMeasure := by
      refine Eq.trans ?_ he
      apply integral_congr_ae
      filter_upwards with ω
      exact mul_right_comm _ _ _
    rw [ht, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [g, X, mul_assoc]

end StressTensor.Color
end
