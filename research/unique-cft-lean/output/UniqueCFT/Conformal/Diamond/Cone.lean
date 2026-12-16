module

public import UniqueCFT.Conformal.Diamond.CapLine
public import UniqueCFT.Analysis.Modular.Limit.Nested

/-! The unbounded future cone from nested finite diamonds. The real
diagonal identities are sufficient for standardness and for strong
differentiation of the limiting modular group on the given domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.CapLine

open Filter UniqueCFT.Modular
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : ℝ} {K : ℝ → ℝ → symmetricPart D}
    {M : VonNeumannAlgebra E} {N : ι → VonNeumannAlgebra E} {Ω : E}
    {l : Filter ι} [l.NeBot] {r : ι → ℝ}

variable (ha : CapLine L K) (hd : Dense (D : Set E)) (h : Cyclic M Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hc : CoreFor (eventual N l) M) (hn : ∀ᶠ i in l, N i ≤ M)
    (hr : Tendsto r l atTop)

include ha hd h k k' hc hn hr

/-- Separation at any chosen apex, before a modular action for the
limiting cone is used. -/
theorem cyclic_dual {T : ℝ}
    (hv : ∀ ξ : D, ∀ᶠ i in l, HasDerivAt
      (fun t => motion (standard (k i) (k' i)) t ξ.val) (skewValue ξ (K T (r i))) 0) :
    Cyclic M.commutant Ω := by
  refine nested_cyclic_dual h k k' hc hn hd ?_
  intro x hx
  let ξ : D := ⟨x,hx⟩
  have hl := (ha.skew_limit hd T (lt_add_one L) ξ).comp hr
  obtain ⟨b,hb⟩ := hl.norm.isBoundedUnder_le
  exact ⟨fun i => skewValue ξ (K T (r i)), b, (hv ξ).and hb⟩

/-- The modular generator of the cone is the two-diamond intercept,
uniformly in the choice of the finite comparison length. -/
theorem derivative_intercept (h' : Cyclic M.commutant Ω) {T : ℝ}
    (hv : ∀ ξ : D, ∀ᶠ i in l, HasDerivAt
      (fun t => motion (standard (k i) (k' i)) t ξ.val) (skewValue ξ (K T (r i))) 0)
    {a : ℝ} (ha' : L < a) (ξ : D) :
    HasDerivAt (fun t => motion (standard h h') t ξ.val)
      (skewValue ξ (capIntercept K T a)) 0 :=
  nested_derivative h h' k k' hc hn ((ha.skew_limit hd T ha' ξ).comp hr) (hv ξ)

/-- At the origin one can use equal finite radii about the two
interior centers. Both diamonds then contain a neighborhood of the
origin and the difference is taken only on the common domain. -/
theorem derivative_interior (h' : Cyclic M.commutant Ω)
    (hv : ∀ ξ : D, ∀ᶠ i in l, HasDerivAt
      (fun t => motion (standard (k i) (k' i)) t ξ.val) (skewValue ξ (K 0 (r i))) 0)
    {R : ℝ} (hR : L < 2*R) (ξ : D) :
    HasDerivAt (fun t => motion (standard h h') t ξ.val)
      (skewValue ξ (K (R/2-R) (2*R)) - skewValue ξ (K (-R/2-R) (2*R))) 0 := by
  rw [← map_sub, ha.interior hd hR hR]
  exact ha.derivative_intercept hd h k k' hc hn hr h' hv hR ξ

/-- Joint standardness and the interior formula. -/
theorem future (hv : ∀ ξ : D, ∀ᶠ i in l, HasDerivAt
    (fun t => motion (standard (k i) (k' i)) t ξ.val) (skewValue ξ (K 0 (r i))) 0) :
    ∃ h' : Cyclic M.commutant Ω, ∀ R : ℝ, L < 2*R → ∀ ξ : D,
      HasDerivAt (fun t => motion (standard h h') t ξ.val)
        (skewValue ξ (K (R/2-R) (2*R)) - skewValue ξ (K (-R/2-R) (2*R))) 0 := by
  have h' := ha.cyclic_dual hd h k k' hc hn hr hv
  exact ⟨h', fun _ hR => ha.derivative_interior hd h k k' hc hn hr h' hv hR⟩

end UniqueCFT.Diamond.CapLine
end
