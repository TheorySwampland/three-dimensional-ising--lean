module

public import UniqueCFT.Conformal.Probe.Profile
import Mathlib.Tactic.Positivity

/-! Order-by-order displacement bounds, including the Jacobian cost
of all labels. The cost parameter C is the final constant after summing
the collision branches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Observation.Collision Filter Topology

/-- Geometric ratio contributed by one insertion point. -/
def kernelRatio (s : Regime) (J C : ℝ) : ℝ :=
  J * (C * s.l ^ kappa s.γ) ^ 2

/-- Velocity-independent constant left after extracting all per-label
factors at the squared level. -/
def kernelFactor (s : Regime) (d : ℕ) : ℝ := ((d : ℝ) / s.l) ^ 2

/-- Square integral budget before changing variables. -/
def derivativeCost (s : Regime) (d : ℕ) (H C : ℝ) (n : ℕ) : ℝ :=
  ((d : ℝ) * (H * C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n)) ^ 2

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {B Ω : ι → Type*} [∀ i, MeasurableSpace (B i)] [∀ i, Fintype (Ω i)]
  {l : Filter ι} {ρ : ∀ i, Measure (B i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {μ : Measure X} [IsAddHaarMeasure μ] {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {p : ∀ i, B i → Ω i → ℝ} {ξ : ∀ i, Ω i → X → ℝ}
  {g : X → ℝ → X} {v : ℝ → X → I → ℝ} {e : I → X} {h : ι → ℝ}
  {s : Regime} {H J C : ℝ} {n : ℕ}

/-- The unweighted spatial estimate at one order. -/
theorem eventually_displacement_le
    (hh : Tendsto h l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < h i)
    (he : ∀ k, ‖e k‖ ≤ 1) (hJ : 0 ≤ J)
    (mv : ∀ k, Measurable fun z : ℝ × X => v z.1 z.2 k)
    (mp : ∀ᶠ i in l, ∀ a, Measurable fun b => p i b a)
    (mξ : ∀ᶠ i in l, ∀ a, Measurable (ξ i a))
    (hi : ∀ᶠ i in l, MemLp (displacement (kernel (p i) (ξ i) n) (positions g)) 2
      ((ρ i).prod (locations (μ.restrict U) n)))
    (hsep : InteriorEstimate l ρ (locations μ n) (Set.univ.pi (fun _ => U))
      h (axes e) (rates v) (positions g) (fun i => kernel (p i) (ξ i) n)
      (J ^ n) (derivativeCost s (Fintype.card I) H C n))
    (c : ℝ) (hc : kernelFactor s (Fintype.card I) * H ^ 2 *
      kernelRatio s J C ^ n * n.factorial < c) :
    ∀ᶠ i in l, (∫ z, displacement (kernel (p i) (ξ i) n) (positions g) z ^ 2
      ∂(ρ i).prod (locations (μ.restrict U) n)) ≤ c := by
  have heq : (locations μ n).restrict (Set.univ.pi (fun _ => U)) =
      locations (μ.restrict U) n := Measure.restrict_pi_pi _ _
  have : IsFiniteMeasure ((locations μ n).restrict (Set.univ.pi (fun _ => U))) := by
    rw [heq]
    infer_instance
  have mvs (k : I × Fin n) :
      Measurable (fun z : ℝ × (Fin n → X) => rates v z.1 z.2 k) := by
    have hm : Measurable (fun z : ℝ × (Fin n → X) => (z.1, z.2 k.2)) :=
      measurable_fst.prodMk ((measurable_pi_apply k.2).comp measurable_snd)
    exact (mv k.1).comp hm
  have mf : ∀ᶠ i in l, Measurable (fun z : B i × (Fin n → X) =>
      kernel (p i) (ξ i) n z.1 z.2) := by
    filter_upwards [mp, mξ] with i mpi mξi
    unfold kernel Overlap.weightedMoment
    fun_prop
  have hc' : J ^ n * derivativeCost s (Fintype.card I) H C n < c :=
    (factorial_cost s n (Fintype.card I) H C J).trans_lt hc
  rw [← heq] at hi ⊢
  exact hsep.endpoint hp hh (axes_norm_le e he) mvs mf hi
    (pow_nonneg hJ n) (sq_nonneg _) c hc'

end UniqueCFT.Probe
end
