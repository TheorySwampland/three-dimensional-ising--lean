module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit
public import NonzeroQFT.MomentBound
public import NonzeroQFT.MomentTruncation

/-! Mixed Schwartz moments of weakly convergent magnetization laws. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Each finite product of smeared fields has uniformly bounded second moment on
the prescribed sequence of probe-normalized lattice laws. The bound can depend on
the smearing tests and their number. -/
def HasUniformProbeMomentBounds (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest), ∃ C : ℝ, ∀ j,
    Integrable (fun ω : TemperedField => (∏ i, ω (f i)) ^ 2) (probeFieldLaw ν p (a j)).toMeasure ∧
    (∫ ω : TemperedField, (∏ i, ω (f i)) ^ 2 ∂(probeFieldLaw ν p (a j)).toMeasure) ≤ C

/-- Weak convergence transports every mixed moment along a sequence with uniformly
bounded second moments of the corresponding products. -/
theorem IsProbeTangent.probeMomentsConverge {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ht : IsProbeTangent ν p a μ)
    (hb : HasUniformProbeMomentBounds ν p a) : ProbeMomentsConverge ν p a μ := by
  intro n f
  let g (ω : TemperedField) : ℝ := ∏ i, ω (f i)
  have hg : Continuous g := continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  obtain ⟨C, h⟩ := hb n f
  have hlim := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto ht.2 hg
    (fun j => (h j).1) (fun j => (h j).2)
  have hL1 (law : FieldLaw) (hsq : Integrable (fun ω => (g ω) ^ 2) law.toMeasure) :
      Integrable g law.toMeasure :=
    ((memLp_two_iff_integrable_sq hg.measurable.aestronglyMeasurable).2 hsq).integrable (by norm_num)
  exact ⟨hL1 μ hlim.1, fun j => hL1 _ (h j).1,
    NonzeroQFT.tendsto_integral_of_sq_bounds ht.2 hg hlim h⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
