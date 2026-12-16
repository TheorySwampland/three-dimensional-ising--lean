module

public import UniqueCFT.Entropy.Kosaki.Chart
public import UniqueCFT.Entropy.Kosaki.PhysicalLimit

/-! Sufficient scalar L² data for the strong vector hypotheses of the
two-copy Gram transfer. Both functions are sampled from the same pair
of full records on the common probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Transfer Fiber
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V B C R A D : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (D n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {T : ∀ n, A n → D n → ℝ}

/-- A realization of the physical two-copy vectors on the common
independent draws of whole records. -/
structure CoupledDraw (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (T : ∀ n, A n → D n → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : E →ₗᵢ[ℝ] Lp ℝ 2 μ) where
  chart : ∀ n, VacuumChart (T n) (M n).vacuum
  draw : ∀ n, Draw μ (T n)
  recover : ∀ a, ∃ u : ∀ n, DoubleSpace (U n) (V n) (B n) (C n),
    Tendsto (fun n => (chart n).observation (draw n) (u n)) atTop (𝓝 (e a))

namespace CoupledDraw

variable {e : E →ₗᵢ[ℝ] Lp ℝ 2 μ} (L : CoupledDraw M T μ e)

def coupling : HilbertCoupling (fun n => DoubleSpace (U n) (V n) (B n) (C n)) E (Lp ℝ 2 μ) :=
  ⟨fun n => (L.chart n).observation (L.draw n), e, L.recover⟩

theorem vacuum {v : E} (hv : e v =ᵐ[μ] fun _ => (1 : ℝ)) :
    StrongApproximation L.coupling.compare (fun n => (M n).vacuum) v := by
  apply L.coupling.strong_of_tendsto
  refine tendsto_const_nhds.congr fun n => ?_
  exact Lp.ext (hv.trans ((L.chart n).observation_vacuum (L.draw n)).symm)

/-- Scalar change of measure on the visible coordinates. -/
def observable (n : ℕ) (f : B n → U n × V n → ℝ) (a : A n) (b : D n) :=
  let wu := (L.chart n).e.symm (a, b)
  (M n).correction wu.1 wu.2 * f wu.1.1 wu.2

/-- Multiply the observable by the conditional product moment. -/
def conditional (n : ℕ) {m : ℕ} (h : Fin m → R n → ℝ) (i j : Fin m)
    (f : B n → U n × V n → ℝ) (a : A n) (b : D n) :=
  let wu := (L.chart n).e.symm (a, b)
  (∑ r, (M n).p (wu.1.1, r) * h i r * h j r) * L.observable n f a b

theorem densityRecovery {x : E →L[ℝ] E} {q : ℝ}
    (ha : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (h : ∀ n, Fin m → R n → ℝ)
      (f : ∀ n, Fin m → B n → U n × V n → ℝ) (a : Fin m → E) (b : Fin m → Fin m → E),
      (∀ i, Tendsto (fun n => (L.draw n).lift (L.observable n (f n i))) atTop (𝓝 (e (a i)))) ∧
      (∀ i j, Tendsto (fun n => (L.draw n).lift (L.conditional n (h n) i j (f n j)))
        atTop (𝓝 (e (b i j)))) ∧
      (∀ᶠ n in atTop, (∑ ω, (M n).p ω * ∑ u, (M n).g ω.1 u ^ 2 *
        ((M n).D ω u - separated (h n) (f n) ω u) ^ 2) ≤ η ^ 2) ∧
      dist (∑ i, ∑ j, ⟪a i, x (b i j)⟫) q ≤ η) :
    DensityRecovery M (StrongApproximation L.coupling.compare) x q := by
  intro η hη
  obtain ⟨m, h, f, a, b, hl, hr, he, hq⟩ := ha η hη
  refine ⟨m, h, f, a, b, ?_, ?_, he, hq⟩
  · intro i
    apply L.coupling.strong_of_tendsto
    refine (hl i).congr fun n => ?_
    exact congrArg (L.draw n).lift (funext fun y => funext fun z =>
      ((M n).read_embed (L.chart n) (f n i) y z).symm)
  · intro i j
    apply L.coupling.strong_of_tendsto
    refine (hr i j).congr fun n => ?_
    exact congrArg (L.draw n).lift (funext fun y => funext fun z =>
      ((M n).read_conditionalVector (L.chart n) (h n) i j (f n j) y z).symm)

end CoupledDraw
end UniqueCFT.Entropy.Kosaki
end
