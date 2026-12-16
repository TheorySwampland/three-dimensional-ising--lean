module

public import UniqueCFT.Lattice.Observation.Estimate
public import UniqueCFT.Lattice.Overlap.Input

/-!
Concrete local readouts in a pinned model. The exterior signal and
interior report may observe the same spin. The model and input arrays may
be indexed by different grids and need not use the same orthogonal basis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real Filter Gaussian Overlap Erasure Mixture
open scoped RealInnerProductSpace Classical

variable {B E V : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D I : Finset Site} {S : Finset ↥D} {J : V → V → ℝ} {H : B → V → ℝ}
    {x : V} {R : ↥D ↪ V} {v : ↥D → B} {a : ↥I → B} {w : ↥S → E} {s : ℝ}

/-- Preservation of the ordinary graph and exterior fields in each local
window. The ambient graph may carry additional terminals and wiring. -/
structure ArrayGeometry (S : Finset ↥D) (J : V → V → ℝ) (H : B → V → ℝ)
    (x : V) (R : ↥D ↪ V) (v : ↥D → B) (s : ℝ) : Prop where
  window : ∀ i : ↥S, WindowEmbedding J ((localInclusion i.val s).trans R)
    (localCenter i.val s) ⌊s⌋₊
  far : ∀ (i : ↥S) (j : ↥(localBox i.val s)), latticeRadius (j.val - i.val.val) < ⌊s⌋₊ →
    R (localInclusion i.val s j) ≠ x
  agree : ∀ (i : ↥S) (j : ↥(localBox i.val s)), latticeRadius (j.val - i.val.val) < ⌊s⌋₊ →
    ∀ b, H b (R (localInclusion i.val s j)) = ⟪v (localInclusion i.val s j), b⟫

/-- The same array of report coordinates gives the same field on an
embedded image. -/
theorem field_embed {U ι : Type*} [Fintype ι]
    (e : U ↪ V) (r : ι → U) (u : ι → E) (y : E) (i : U) :
    field (e ∘ r) u y (e i) = field r u y i := by
  simp only [field, Function.comp_apply, e.injective.eq_iff]

variable [Fintype V] [DecidableEq V] [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : CriticalState} {t L ε d p A : ℝ}

/-- The larger latent space keeps all the original noise. Each retained
input signal deletes only terms orthogonal to its model window. -/
def arrayLaw (I : Finset Site) (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [FiniteDimensional ℝ B] : Measure ((↥I → Bool) × B) :=
  (finiteLaw (gridPrior I)).prod (stdGaussian B)

omit [BorelSpace B] in
instance arrayLaw_probability : IsProbabilityMeasure (arrayLaw I B) := by
  have := finiteLaw_probability (gridPrior_nonneg I) (gridPrior_sum I)
  unfold arrayLaw
  infer_instance

/-- Realize the external record of the actual input and the fresh local
noise using the original input spins and two independent Gaussian vectors. -/
theorem report_preserving (a : ↥I → B) :
    MeasurePreserving (report (inputSignal a)) (arrayLaw I B) (inputLaw a) :=
  measurePreserving_report (gridPrior I) (inputSignal a) (gridPrior_nonneg I)

/-- Build all local projections and local reference densities from the
concrete arrays. The second-moment estimates use only the visible input
sites, whose diameter is controlled by the interaction range. -/
def ArrayGeometry.readout (geom : ArrayGeometry S J H x R v s)
    (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L) (hε : ε ≤ 1)
    (hsmall : ε ≤ gradientThreshold 2) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a) (hw : Signal.Orthogonal w)
    (hvis : InteractionRange v a s (L * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
    (hm : ∀ i, ‖v i‖ ^ 2 + ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t) :
    LocalReadout ν (arrayLaw I B) J (H ∘ report (inputSignal a))
      (R ∘ (Subtype.val : ↥S → ↥D)) w s ε where
  D := D
  chart := Subtype.val
  dose := hd.window hs _ Subtype.val_injective hdiam w (fun i => by
    have hl := hm i.val
    rw [extendDirection_apply] at hl
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hl)
  orthogonal := hw
  κ i := ↥(localBox i.val s)
  F _ := WithLp 2 (B × E)
  T i := localBox i.val s
  t _ := id
  center i := localCenter i.val s
  w i := joinedDirection v w (localInclusion i.val s)
  localDose i := hd.localBox hL hs i.val _ (fun j => by
    rw [joinedDirection_sq]
    exact hm _)
  localOrthogonal _ := joinedDirection_orthogonal hv hw _
  density i := Mixture.density (gridPrior I) (augmented E (localInput v a i.val s))
  projection i := joinedReport (localInput v a i.val s)
  normalized _ := isDensity (gridPrior I) _ (gridPrior_nonneg I) (gridPrior_sum I)
  second i := augmented_moment E (hvis.local_moment ha hs ht hd hε hsmall hi i.val)
  law _ := joinedReport_preserves (gridPrior_nonneg I) (gridPrior_sum I) _
  embed i := (localInclusion i.val s).trans R
  window i := geom.window i
  site _ := rfl
  agree i := by
    refine Eventually.of_forall fun z j hj => ?_
    change H (report (inputSignal a) z.1) (R (localInclusion i.val s j)) +
      field (R ∘ (Subtype.val : ↥S → ↥D)) w z.2 (R (localInclusion i.val s j)) = _
    rw [geom.agree i j hj, field_embed, ← field_id]
    exact joined_field (inner_localInput v a i.val s j) z

end UniqueCFT.Observation.Gibbs
end
