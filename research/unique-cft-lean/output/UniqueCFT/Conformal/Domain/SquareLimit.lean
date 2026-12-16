module

public import UniqueCFT.Conformal.Domain.SquareRegular
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Passing a uniform separated-cell estimate to a limiting pair of slices
requires weak convergence of the two recorded quantities only. The square
may be unbounded and no separate uniform integrability is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X]
variable {ι : Type*} {l : Filter ι} [l.NeBot] {B : ℝ}

theorem squareTest_map_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → X} {F : Ω → ℝ} (hp : Measurable p) (hf : Measurable F) :
    SquareTest (μ.map (fun ω => (F ω, p ω))) Prod.snd Prod.fst B ↔ SquareTest μ p F B := by
  have hm := (hf.prodMk hp).aemeasurable (μ := μ)
  unfold SquareTest
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  have h₁ (k : ℕ) : Continuous (fun p : ℝ × X => min (p.1 ^ 2) k * g p.2) :=
    ((continuous_fst.pow 2).min continuous_const).mul (hg.comp continuous_snd)
  have h₂ : Continuous (fun p : ℝ × X => g p.2) := hg.comp continuous_snd
  simp_rw [integral_map hm (h₁ _).measurable.aestronglyMeasurable,
    integral_map hm h₂.measurable.aestronglyMeasurable]

omit [l.NeBot] in
private theorem bounded_pair_tendsto {μ : ProbabilityMeasure (ℝ × X)}
    {m : ι → ProbabilityMeasure (ℝ × X)} (hm : Tendsto m l (𝓝 μ))
    {g : ℝ × X → ℝ} {K : ℝ} (hg : Continuous g) (hb : ∀ z, g z ∈ Icc 0 K) :
    Tendsto (fun j => ∫ z, g z ∂(m j).toMeasure) l (𝓝 (∫ z, g z ∂μ.toMeasure)) := by
  let G := BoundedContinuousFunction.mkOfBound (⟨g, hg⟩ : C(ℝ × X, ℝ)) K (by
    intro x y
    change dist (g x) (g y) ≤ K
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm G

theorem squareTest_of_tendsto {μ : ProbabilityMeasure (ℝ × X)}
    {m : ι → ProbabilityMeasure (ℝ × X)} {b : ι → ℝ} (hm : Tendsto m l (𝓝 μ))
    (hb : Tendsto b l (𝓝 B))
    (h : ∀ᶠ j in l, SquareTest (m j).toMeasure Prod.snd Prod.fst (b j)) :
    SquareTest μ.toMeasure Prod.snd Prod.fst B := by
  intro g hg hu k
  have h₁ : Continuous (fun p : ℝ × X => min (p.1 ^ 2) k * g p.2) :=
    ((continuous_fst.pow 2).min continuous_const).mul (hg.comp continuous_snd)
  have hn (p : ℝ × X) : min (p.1 ^ 2) k * g p.2 ∈ Icc (0 : ℝ) k := by
    have hmin : 0 ≤ min (p.1 ^ 2) k := le_min (sq_nonneg _) (Nat.cast_nonneg _)
    exact ⟨mul_nonneg hmin (hu _).1, (mul_le_of_le_one_right hmin (hu _).2).trans
      (min_le_right _ _)⟩
  exact le_of_tendsto_of_tendsto (bounded_pair_tendsto hm h₁ hn)
    ((hb.pow 2).mul (bounded_pair_tendsto hm (hg.comp continuous_snd) (fun z => hu z.2)))
    (h.mono fun _ hj => hj g hg hu k)

theorem conditionalSecond_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {p : Ω → X} {F : Ω → ℝ}
    {m : ι → ProbabilityMeasure (ℝ × X)} {b : ι → ℝ}
    (hp : Measurable p) (hf : Measurable F)
    (hm : Tendsto m l (𝓝 (μ.map (fun ω => (F ω, p ω)))))
    (hb : Tendsto b l (𝓝 B))
    (h : ∀ᶠ j in l, SquareTest (m j).toMeasure Prod.snd Prod.fst (b j)) :
    ConditionalSecond μ.toMeasure p F B :=
  ((squareTest_map_iff hp hf).mp (squareTest_of_tendsto hm hb h)).conditionalSecond hp hf

end UniqueCFT.Diamond.Domain
end
