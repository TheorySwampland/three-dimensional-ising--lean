module

public import UniqueCFT.Lattice.Overlap.Field
public import UniqueCFT.Lattice.Overlap.Local

/-! A true exterior record under a finite input mixture. For each active
site one may keep a different part of that input, provided the omitted
signals have no projection onto the local model directions. All local
comparisons use the same original noise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real Observation Observation.Gibbs
open Observation.Mixture Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace Classical

variable {B E Ω : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]
    {D : Finset Site} {S : Finset ↥D}

/-- Model posterior given the exterior report. Every vertex is allowed
a direction, with zero for the unobserved vertices. -/
def exteriorPrior (v : ↥D → B) : B → (↥D → Bool) → ℝ :=
  posterior (gridPrior D) (Signal.linear v (spin id))

theorem exteriorPrior_eq {v : ↥D → B} (hv : Signal.Orthogonal v) (b : B) :
    exteriorPrior v b = Gibbs.prior (coupling (Grid.graph D)) (field id v b) := by
  rw [exteriorPrior, gridPrior, posterior_eq _ _ _ hv, zero_add]

theorem exteriorPrior_nonneg (v : ↥D → B) (b : B) (σ : ↥D → Bool) :
    0 ≤ exteriorPrior v b σ :=
  posterior_nonneg _ _ (gridPrior_nonneg D) (gridPrior_sum D) b σ

theorem exteriorPrior_sum (v : ↥D → B) (b : B) : ∑ σ, exteriorPrior v b σ = 1 :=
  sum_posterior _ _ (gridPrior_nonneg D) (gridPrior_sum D) b

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ν : CriticalState} {s ε p A : ℝ} {v : ↥D → B} {w : ↥S → E} {q : Ω → ℝ}

omit [FiniteDimensional ℝ B] in
theorem measurable_exteriorPrior (v : ↥D → B) (σ : ↥D → Bool) :
    Measurable (fun b => exteriorPrior v b σ) := measurable_posterior _ _ _

/-- Bounds in the actual exterior law, requiring a second moment only
for the local input mixtures. -/
theorem moments_of_nearby_input
    (h : WindowBound ν s ε (Subtype.val : ↥S → ↥D) w)
    (hv : Signal.Orthogonal v) (hw : Signal.Orthogonal w)
    (hp : 1 ≤ p) (hε : ε ≤ 1) (hsmall : 4 * ε ≤ gradientThreshold p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s)
    (hq : ∀ σ, 0 ≤ q σ) (hq1 : ∑ σ, q σ = 1)
    (U : Ω → B) (P : ↥S → Ω → B)
    (hP : ∀ i, RpowBound (stdGaussian B) (density q (P i)) 2 (√2))
    (T : ↥S → Finset Site) (e : ∀ i, ↥(T i) ↪ ↥D) (c : ∀ i, ↥(T i))
    (he : ∀ i, WindowEmbedding (coupling (Grid.graph D)) (e i) (c i) ⌊s⌋₊)
    (hx : ∀ i, e i (c i) = i.val)
    (ht : ∀ i, WindowBound ν s ε id (joinedDirection v w (e i)))
    (hagree : ∀ i j, latticeRadius (j.val - (c i).val) < ⌊s⌋₊ →
      ∀ σ, ⟪v (e i j), U σ⟫ = ⟪v (e i j), P i σ⟫) :
    let Γ := (densityMeasure (stdGaussian B) (density q U)).prod (stdGaussian E)
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let F := conditionalDensity (exteriorPrior v)
      (Signal.linear w (spin (Subtype.val : ↥S → ↥D)))
    RpowBound Γ F p K ∧ RpowBound Γ F (-p) K := by
  let := finiteLaw_probability hq hq1
  let ρ := (finiteLaw q).prod (stdGaussian B)
  let Q := exteriorPrior v ∘ report U
  have mQ (σ) : Measurable (fun z => Q z σ) :=
    (measurable_exteriorPrior v σ).comp (measurable_report U)
  have hl := h.real_field_moments (ρ := ρ) hw hp hε hsmall hA hArm hs
    (coupling (Grid.graph D)) (fun z => field id v (report U z)) mQ
    (fun z => exteriorPrior_eq hv (report U z)) Subtype.val
    T (fun _ => id) c (fun i => joinedDirection v w (e i)) ht
    (fun i => joinedDirection_orthogonal hv hw _)
    (fun i => density q (augmented E (P i))) (fun i => joinedReport (P i))
    (fun i => isDensity q _ hq hq1) (fun i => augmented_moment E (hP i))
    (fun i => joinedReport_preserves hq hq1 _) e he hx
    (fun i => Filter.Eventually.of_forall fun z j hj => joined_field (hagree i j hj) z)
  have ht' := (measurePreserving_report q U hq).prod (MeasurePreserving.id (stdGaussian E))
  have mf := measurable_conditionalDensity (exteriorPrior v)
    (Signal.linear w (spin (Subtype.val : ↥S → ↥D))) (measurable_exteriorPrior v)
  exact ⟨moment_of_realization ht' mf hl.1, moment_of_realization ht' mf hl.2⟩

end UniqueCFT.Overlap
end
