module

public import UniqueCFT.Conformal.Modular.Table.PhysicalCone
public import UniqueCFT.Geometry.RayCut.Boost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Eliminate the exceptional radii by a single longitudinal boost.
One square tube of sufficiently small area is enough for a given
target depth and height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Geometry.RayCut Entropy.PulseWord.Algebra UniqueCFT.Modular.Inclusion
open MeasureTheory Filter Set
open Entropy.Pulse (planeNet)
open Entropy.Sweep (PlanarLocal)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G) {R a b : ℝ}

/-- Boost a known equality and enlarge the resulting tube only in height. -/
theorem cone_of_small_square (K : Kinematics G) (ha : 0 < a) (_hb : 0 < b)
    (hR : 0 < R) (hsmall : 2 * R ≤ min a b)
    (hs : G.net.alg (tube (2 * R) (2 * R) (2 * R)) = G.net.cut (quad (2 * R)⁻¹)) :
    G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) := by
  let r := 2 * R / a
  have hr : 0 < r := by unfold r; positivity
  have he : a * r = 2 * R := mul_div_cancel₀ _ ha.ne'
  have hu : r * (2 * R) ≤ b := by
    have hk : r ≤ 1 := (div_le_one ha).mpr (hsmall.trans (min_le_left _ _))
    exact (mul_le_of_le_one_left (by positivity) hk).trans (hsmall.trans (min_le_right _ _))
  apply le_antisymm (G.net.mono (tube_subset_region ha b))
  have ht := congrArg (conjugate (boostAt G.vacuum (G.net.cut 0) r)) hs
  rw [show G.net.cut (quad (2 * R)⁻¹) = G.net.alg (region (quad (2 * R)⁻¹)) from rfl,
    K.boost_image _ hr _ (isOpen_tube _ _ _),
    K.boost_image _ hr _ (isOpen_region _), ← he, boost_cone hr] at ht
  change G.net.alg (region (quad a⁻¹)) ≤ _
  rw [← ht]
  rw [← he] at hu
  exact G.net.mono ((boost_tube hr).trans (tube_mono le_rfl hu))

/-- A full-measure family of pulse data yields every positive depth
and height, with no continuity hypothesis on the target radius. -/
theorem all_cone [TopologicalSpace.SeparableSpace H] (v : Vacuum G.vacuum) (D : CutData K.system)
    (hm : PlanarLocal (planeNet G.net))
    (hp : ∀ᵐ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ c ≤ R / 8 ∧
      ∀ n, Nonempty (Physical K.system R (plateau c n))) (ha : 0 < a) (hb : 0 < b) :
    G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) := by
  have hj := countable_jump (M := fun t => G.net.alg (tube 0 t t))
    (fun _ _ h => G.net.mono (tube_mono h h))
  have hreg : ∀ᵐ R : ℝ, RightRegular (fun t => G.net.alg (tube 0 t t)) (2 * R) :=
    ae_iff.mpr ((hj.preimage (show Function.Injective (fun R : ℝ => 2 * R)
      from mul_right_injective₀ two_ne_zero)).measure_zero _)
  have hδ := half_pos (lt_min ha hb)
  have hne : volume (Ioo 0 (min a b / 2)) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨R, hR, hr, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_restrict_of_ae (hreg.and hp))
  obtain ⟨c, hc, hc', hs⟩ := h hR.1
  exact cone_of_small_square K ha hb hR.1 (by linarith only [hR.2])
    (physical_cone K v D hm hR.1 hr hc hc' hs)

end UniqueCFT.Modular.Table
end
