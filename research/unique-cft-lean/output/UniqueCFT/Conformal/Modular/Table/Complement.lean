module

public import UniqueCFT.Conformal.Modular.Table.Geometric
import UniqueCFT.Analysis.Modular.Complement

/-! In the moving-domain application the geometric estimates concern
the commutant of the unmodified matrix corner. Reversal of modular time
places the limiting boost in the convention used by the wedge system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Entropy.PulseWord.Algebra

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : VonNeumannAlgebra H} {P Q X : ℕ → VonNeumannAlgebra H}
    {B : κ → VonNeumannAlgebra H} {V : ℕ → Motion H}

/-- The geometric sign of time, on a general standard algebra. -/
def boostFlow (h : Cyclic M Ω) (hc : Cyclic M.commutant Ω) : Flow (Motion H) where
  atTime := unitary (standard h hc)
  add := unitary_add _

theorem boostFlow_continuous (h : Cyclic M Ω) (hc : Cyclic M.commutant Ω) :
    StronglyContinuous (boostFlow h hc) := motion_continuous _

/-- Recover the unmodified action by lower and upper estimates on
the physical domain, which is the commutant of the joined corner. -/
theorem unmodified_complement (F : ∀ j, Frame Ω (P j) (Q j) (X j))
    {R : Set Point} {N : Net H} (h : Cyclic (N.alg R) Ω) (hc : Cyclic (N.alg R).commutant Ω)
    (hr : IsOpen R)
    (hi : LocalLower N R (fun j => (join (P j) (X j)).commutant) atTop)
    (hv : ToIdentity V atTop) (hvΩ : ∀ j, V j Ω = Ω)
    (hb : IsGLB (Set.range B) (N.alg R))
    (ho : ∀ i, ∀ᶠ j in atTop, conjugate (V j) (join (P j) (X j)).commutant ≤ B i)
    (t : ℝ) : StrongLimit (fun j => (F j).unmodified t) atTop (boostFlow h hc t) := by
  have hu := upper_of_bounds hv hvΩ hb ho
  simp only [VonNeumannAlgebra.commutant_commutant] at hu
  have hd : Cyclic (N.alg R).commutant.commutant Ω := by
    rwa [VonNeumannAlgebra.commutant_commutant]
  have hl := eventual_inner (hi.core hr) Ω
  have hl' : localSpace (N.alg R).commutant.commutant Ω ≤
      innerLimit (fun j => localSpace (join (P j) (X j)).commutant Ω) atTop := by
    rwa [VonNeumannAlgebra.commutant_commutant]
  intro x
  have ht := algebra_motion_limit hc hd (fun j => (F j).right_cyclic)
    (fun j => (F j).right_cocyclic) hu hl' (-t) x
  rw [standard_commutant h hc hd, motion_complement, neg_neg] at ht
  exact ht

end UniqueCFT.Modular.Table
end
