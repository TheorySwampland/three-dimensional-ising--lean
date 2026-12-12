module

public import NonGaussianQFT.Connected

/-! A sign convention for both identical and distinct insertions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- The sum of the three pair products minus the four-point function.
For a centered law this is the negative of the connected moment. -/
def fourthDeficit (μ : FieldLaw) (f : Fin 4 → RealTest) : ℝ :=
  mixedMoment μ ![f 0, f 1] * mixedMoment μ ![f 2, f 3] +
  mixedMoment μ ![f 0, f 2] * mixedMoment μ ![f 1, f 3] +
  mixedMoment μ ![f 0, f 3] * mixedMoment μ ![f 1, f 2] - mixedMoment μ f

theorem fourthDeficit_eq_neg_connected (μ : FieldLaw)
    (hc : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (f : Fin 4 → RealTest) :
    fourthDeficit μ f = -connectedMoment μ f := by
  rw [connectedMoment_four μ hc, fourthDeficit]
  ring

theorem fourthDeficit_const (μ : FieldLaw) (f : RealTest) :
    fourthDeficit μ (fun _ => f) =
      3 * mixedMoment μ (fun _ : Fin 2 => f) ^ 2 - mixedMoment μ (fun _ : Fin 4 => f) := by
  have h : (![f, f] : Fin 2 → RealTest) = fun _ => f := by
    funext i
    fin_cases i <;> rfl
  simp only [fourthDeficit, h]
  ring

/-- No extraction depending on the four tests is needed. -/
theorem ProbeMomentsConverge.tendsto_fourthDeficit {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν p a μ) (f : Fin 4 → RealTest) :
    Tendsto (fun j => fourthDeficit (probeFieldLaw ν p (a j)) f) atTop
      (𝓝 (fourthDeficit μ f)) := by
  have hp (i j : Fin 4) := (hm 2 ![f i, f j]).2.2
  exact ((((hp 0 1).mul (hp 2 3)).add ((hp 0 2).mul (hp 1 3))).add
    ((hp 0 3).mul (hp 1 2))).sub (hm 4 f).2.2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
