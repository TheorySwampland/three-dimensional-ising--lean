module

public import UniqueCFT.Lattice.Overlap.Cube

/-! Inputs that can affect a local field. The model and the input use
arbitrary orthogonal site arrays in the same observation space. Only the
range of nonzero pairings between the two arrays enters the comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real Observation Observation.Gibbs
open Observation.Mixture Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {B E : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : CriticalState} {D I : Finset Site} {S : Finset ↥D}
    {s t L ε d p A : ℝ} {v : ↥D → B} {a : ↥I → B} {w : ↥S → E}

/-- All input sites visible to the local model window. -/
def visible (v : ↥D → B) (a : ↥I → B) (x : ↥D) (s : ℝ) : Finset ↥I :=
  Finset.univ.filter fun k => ∃ i : ↥(localBox x s),
    ⟪v (localInclusion x s i), a k⟫ ≠ 0

/-- Two model positions separated by at most twice the local radius
can interact only with input positions at a comparable local scale. -/
def InteractionRange (v : ↥D → B) (a : ↥I → B) (s t : ℝ) : Prop :=
  ∀ i j : ↥D, (latticeRadius (j.val - i.val) : ℝ) ≤ 2 * s →
    ∀ k l : ↥I, ⟪v i, a k⟫ ≠ 0 → ⟪v j, a l⟫ ≠ 0 →
      (latticeRadius (l.val - k.val) : ℝ) ≤ t

theorem InteractionRange.diameter (h : InteractionRange v a s t)
    (hs : 1 ≤ s) (x : ↥D) (k l : ↥(visible v a x s)) :
    (latticeRadius (l.val.val - k.val.val) : ℝ) ≤ t := by
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp k.property).2
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp l.property).2
  exact h (localInclusion x s i) (localInclusion x s j)
    (localBox_diameter x hs i j) k.val l.val hi hj

/-- The full input vector on a free finite domain. -/
def inputSignal (a : ↥I → B) := Signal.linear a (spin id)

/-- Only sites of the input intersecting one model window are retained. -/
def localInput (v : ↥D → B) (a : ↥I → B) (x : ↥D) (s : ℝ) :=
  Signal.linear (fun k : ↥(visible v a x s) => a k.val) (spin Subtype.val)

theorem inner_localInput (v : ↥D → B) (a : ↥I → B) (x : ↥D) (s : ℝ)
    (i : ↥(localBox x s)) (σ : ↥I → Bool) :
    ⟪v (localInclusion x s i), inputSignal a σ⟫ =
      ⟪v (localInclusion x s i), localInput v a x s σ⟫ := by
  apply inner_restrict_signal
  intro k hk
  by_contra h
  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h⟩)

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Distribution of the exterior under the actual input. -/
def inputLaw (a : ↥I → B) : Measure B :=
  densityMeasure (stdGaussian B) (density (gridPrior I) (inputSignal a))

instance (a : ↥I → B) : IsProbabilityMeasure (inputLaw a) :=
  (isDensity (gridPrior I) _ (gridPrior_nonneg I) (gridPrior_sum I)).isProbabilityMeasure

/-- A uniform second moment for the windowed input, regardless of the
number of input spins outside that window. -/
theorem InteractionRange.local_moment (h : InteractionRange v a s (L * t))
    (ha : Signal.Orthogonal a) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hd : DoseThreshold ν L ε d) (hε : ε ≤ 1) (hsmall : ε ≤ gradientThreshold 2)
    (hw : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t) (x : ↥D) :
    RpowBound (stdGaussian B) (density (gridPrior I) (localInput v a x s)) 2 (√2) := by
  have hwin := hd.window ht (Subtype.val : ↥(visible v a x s) → ↥I)
    Subtype.val_injective (h.diameter hs x) (fun i => a i.val) (fun i => hw i.val)
  exact (hwin.moments (restrict_orthogonal ha _) (by norm_num) hε hsmall).1

/-- The local exterior input and the larger original input yield the
same fields at all retained sites. This reduces both signs of the
likelihood moment estimate to deterministic lattice geometry and doses. -/
theorem moments_of_grid_arrays (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L)
    (hε : ε ≤ 1) (hp : 1 ≤ p) (hsmall : 4 * ε ≤ gradientThreshold p)
    (hsmall' : ε ≤ gradientThreshold 2) (hA : 0 ≤ A) (hArm : ArmError ν A)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a) (hw : Signal.Orthogonal w)
    (hvis : InteractionRange v a s (L * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
    (hm : ∀ i, ‖v i‖ ^ 2 + ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t) :
    let Γ := (inputLaw a).prod (stdGaussian E)
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let F := conditionalDensity (exteriorPrior v)
      (Signal.linear w (spin (Subtype.val : ↥S → ↥D)))
    RpowBound Γ F p K ∧ RpowBound Γ F (-p) K := by
  have hwin := hd.window hs (Subtype.val : ↥S → ↥D) Subtype.val_injective hdiam w
    (fun i => by
      have hl := hm i.val
      rw [extendDirection_apply] at hl
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hl)
  refine moments_of_nearby_input hwin hv hw hp hε hsmall hA hArm hs
    (gridPrior_nonneg I) (gridPrior_sum I) (inputSignal a)
    (fun i => localInput v a i.val s)
    (fun i => hvis.local_moment ha hs ht hd hε hsmall' hi i.val)
    (fun i => localBox i.val s) (fun i => localInclusion i.val s)
    (fun i => localCenter i.val s) (fun i => localBox_embedding i.val s)
    (fun _ => rfl) ?_ (fun i j _ => inner_localInput v a i.val s j)
  intro i
  apply hd.localBox hL hs
  intro j
  rw [joinedDirection_sq]
  exact hm _

end UniqueCFT.Overlap
end
