module

public import UniqueCFT.Lattice.Overlap.Localized.Dose

/-! The original model and input keep all directions. The estimate uses
only the rows of the model truncations and the corresponding visible
input directions, so no change of the exterior prior is needed. -/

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

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A uniform second moment for the windowed input, regardless of the
number of input spins outside that window. -/
theorem InteractionRange.visible_moment (h : InteractionRange v a s (L * t))
    (ha : Signal.Orthogonal a) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hd : DoseThreshold ν L ε d) (hε : ε ≤ 1) (hsmall : ε ≤ gradientThreshold 2)
    (x : ↥D) (hw : ∀ k : ↥(visible v a x s), ‖a k.val‖ ^ 2 ≤ d / varianceScale ν t) :
    RpowBound (stdGaussian B) (density (gridPrior I) (localInput v a x s)) 2 (√2) := by
  have hwin := hd.window ht (Subtype.val : ↥(visible v a x s) → ↥I)
    Subtype.val_injective (h.diameter hs x) (fun i => a i.val) hw
  exact (hwin.moments (restrict_orthogonal ha _) (by norm_num) hε hsmall).1

/-- The local exterior input and the larger original input yield the
same fields at all retained sites. This reduces both signs of the
likelihood moment estimate to deterministic lattice geometry and doses. -/
theorem moments_of_local_arrays (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L)
    (hε : ε ≤ 1) (hp : 1 ≤ p) (hsmall : 4 * ε ≤ gradientThreshold p)
    (hsmall' : ε ≤ gradientThreshold 2) (hA : 0 ≤ A) (hArm : ArmError ν A)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a) (hw : Signal.Orthogonal w)
    (hvis : InteractionRange v a s (L * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
    (hm : ∀ i : ↥S, ∀ j : ↥(localBox i.val s),
      ‖v (localInclusion i.val s j)‖ ^ 2 + ‖extendDirection w (localInclusion i.val s j)‖ ^ 2 ≤
        d / varianceScale ν s)
    (hi : ∀ i : ↥S, ∀ k : ↥(visible v a i.val s), ‖a k.val‖ ^ 2 ≤ d / varianceScale ν t) :
    let Γ := (inputLaw a).prod (stdGaussian E)
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let F := conditionalDensity (exteriorPrior v)
      (Signal.linear w (spin (Subtype.val : ↥S → ↥D)))
    RpowBound Γ F p K ∧ RpowBound Γ F (-p) K := by
  have hwin := hd.window hs (Subtype.val : ↥S → ↥D) Subtype.val_injective hdiam w
    (fun i => by
      have hl := hm i (localCenter i.val s)
      change ‖v i.val‖ ^ 2 + ‖extendDirection w i.val‖ ^ 2 ≤ _ at hl
      rw [extendDirection_apply] at hl
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hl)
  refine moments_of_nearby_input hwin hv hw hp hε hsmall hA hArm hs
    (gridPrior_nonneg I) (gridPrior_sum I) (inputSignal a)
    (fun i => localInput v a i.val s)
    (fun i => hvis.visible_moment ha hs ht hd hε hsmall' i.val (hi i))
    (fun i => localBox i.val s) (fun i => localInclusion i.val s)
    (fun i => localCenter i.val s) (fun i => localBox_embedding i.val s)
    (fun _ => rfl) ?_ (fun i j _ => inner_localInput v a i.val s j)
  intro i
  apply hd.localBox hL hs
  intro j
  rw [joinedDirection_sq]
  exact hm i j

end UniqueCFT.Overlap
end

