module

public import UniqueCFT.Conformal.Modular.Table.Radius
public import UniqueCFT.Conformal.Modular.Table.Complement
public import UniqueCFT.Geometry.RayCut.Lower
public import UniqueCFT.Geometry.RayCut.Upper
import Mathlib.Tactic.Positivity

/-! The moving swept domains give the canonical boost of the tube.
The lower estimate is local on open sets. The upper one applies
to the full domain after one vanishing translation at each index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Geometry.RayCut Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {R : ℝ} {N : Net H} {T : Translation H} {A : ℕ → Set Point}
    {P Q X : ℕ → VonNeumannAlgebra H}

theorem tube_lower (N : Net H) (hR : 0 < R) (hl : Covers R A) :
    LocalLower N (tube (2 * R) (2 * R) (2 * R)) (fun j => N.alg (A j)) atTop := by
  intro p hp
  obtain ⟨W, hw, hx, hu⟩ := hl.lower hR hp
  exact ⟨W, hw, hx, hu.mono fun _ h => N.mono h⟩

theorem tube_upper (Ω : H) (ht : T.Covariant N.alg)
    (hreg : RightRegular (fun t => N.alg (tube 0 t t)) (2 * R))
    (hu : Enclosure (2 * R) A) :
    localSpace (N.alg (tube (2 * R) (2 * R) (2 * R))).commutant Ω ≤
      innerLimit (fun j => localSpace (N.alg (A j)).commutant Ω) atTop := by
  refine upper_translation Ω ht hu.offset_tendsto
    (regular_bound (right_tube ht hreg (2 * R))) ?_
  exact fun b => (hu.upper b.property).mono fun _ h => N.mono h

/-- The commutant of the tube is cyclic by inclusion in a standard
parabolic cut, independently of any modular action on the tube. -/
theorem tube_cocyclic {S : System H} (h : Realized S.modular (S.net.cut 0))
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Cyclic (S.net.alg (tube a a b)).commutant S.modular.vacuum := by
  have hp := h.path (S.path (Allowed.parabolic (inv_pos.mpr ha) 0 0))
  exact Entropy.PulseWord.Algebra.Cyclic.mono hp.cocyclic
    (anti (S.net.mono (tube_subset_region ha b)))

/-- The full strong-limit field of the moving table, for the physical
choice where the swept region is the commutant of the joined corner. -/
theorem tube_limit (F : ∀ j, Frame Ω (P j) (Q j) (X j))
    (hR : 0 < R) (ht : T.Covariant N.alg)
    (hreg : RightRegular (fun t => N.alg (tube 0 t t)) (2 * R))
    (he : ∀ j, (join (P j) (X j)).commutant = N.alg (A j))
    (hl : Covers R A) (hu : Enclosure (2 * R) A)
    (h : Cyclic (N.alg (tube (2 * R) (2 * R) (2 * R))) Ω)
    (hc : Cyclic (N.alg (tube (2 * R) (2 * R) (2 * R))).commutant Ω)
    (t : ℝ) : StrongLimit (fun j => (F j).unmodified t) atTop (boostFlow h hc t) := by
  have h₁ := eventual_inner ((tube_lower N hR hl).core (isOpen_tube _ _ _)) Ω
  have h₂ := tube_upper Ω ht hreg hu
  simp only [← he, VonNeumannAlgebra.commutant_commutant] at h₁ h₂
  have hd : Cyclic (N.alg (tube (2 * R) (2 * R) (2 * R))).commutant.commutant Ω := by
    rwa [VonNeumannAlgebra.commutant_commutant]
  intro x
  have h₃ := algebra_motion_limit hc hd (fun j => (F j).right_cyclic)
    (fun j => (F j).right_cocyclic) h₂ (by
      rw [VonNeumannAlgebra.commutant_commutant]
      exact h₁) (-t) x
  rw [standard_commutant h hc hd, motion_complement, neg_neg] at h₃
  exact h₃

end UniqueCFT.Modular.Table
end
