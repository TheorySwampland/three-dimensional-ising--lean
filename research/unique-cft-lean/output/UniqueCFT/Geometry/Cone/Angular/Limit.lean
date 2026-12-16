module

public import UniqueCFT.Geometry.Cone.Axis
public import UniqueCFT.Geometry.Cone.Angular.Pair

/-! The direct angular comparison gives the two scalar cap identities.
The original mean and monotonicity requirements are retained at every
long vertical interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open Filter Set MeasureTheory
open scoped Topology

/-- The data at one endpoint and one admissible vertical length. -/
structure AngularComparison (L : ℝ → ℝ) (t b : ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  side : CapSide t b H
  monotone : ∀ᵐ θ ∂turn, AntitoneOn (fun ε => H ε θ) (Ioc 0 1)
  measurable : ∀ ε ∈ Ioc (0 : ℝ) 1, Measurable (H ε)
  pair : ∀ ε ∈ Ioc (0 : ℝ) 1, ProfilePair ε t (H ε) L

variable {t b : ℝ} {L : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

theorem AngularComparison.hasCap (h : AngularComparison L t b H)
    (hl : MonotoneOn L (Ici t)) (hc : ∀ a ∈ Ici t, ContinuousWithinAt L (Icc t a) a) :
    HasCap L t b := by
  intro ht
  obtain ⟨C,hi,hu,hb⟩ := h.side
  have he := EqualMean.tilt_limit ht
    (fun ε hε => (h.pair ε hε).equalMean ht hε (h.measurable ε hε))
    hi h.monotone hu hl hc
  obtain ⟨hint,hint'⟩ := mean_arcsine (F := fun x => L (t/x)) he.right
  exact ⟨⟨hint,hint'.trans (he.eq.symm.trans hb)⟩,hl,hc⟩

end UniqueCFT.Geometry.Cone
end
