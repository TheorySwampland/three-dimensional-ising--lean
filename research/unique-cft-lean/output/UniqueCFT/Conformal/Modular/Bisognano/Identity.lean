module

public import UniqueCFT.Conformal.Modular.Bisognano.Continuation
public import UniqueCFT.Conformal.Modular.Bisognano.Space
public import UniqueCFT.Analysis.Modular.Bisognano.Vector
public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Field.Ordered.WedgeTotal

/-!
# Bisognano–Wichmann for the magnetic Wightman wedge

We only require commutation of the two opposite magnetic algebras.
The modular operators are the canonical ones obtained from the
vacuum, and the comparison operators are the actual boost and
reflection acting on Schwartz words. In particular the opposite
algebra exhausts the full commutant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open UniqueCFT.Geometry QFTInfra.Foundation QFTInfra.WightmanAxiom GNS GNS.Spectrum
open GNS.Spectrum.Wick UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

variable (h : Pair E R) (hl : left R ≤ (right R).commutant)

def wedgeSpace := standard (right_standard h hl).1 (right_standard h hl).2

theorem crossing (u : WedgeWord n) : Crossing (wedgeSpace h hl) (continuation h u) where
  hol := continuation_hol h u
  cont := continuation_cont h u
  bound := continuation_bound h u
  lower t := by
    rw [continuation_lower]
    exact boost_mem _ (ordered_mem (right_standard h hl) u)
  upper t := by
    rw [continuation_upper]
    exact reflected_mem hl (boost_mem _ (ordered_mem (right_standard h hl) u))

theorem word_motion (u : WedgeWord n) (t : ℝ) :
    motion (wedgeSpace h hl) t (u.vector R) = boostUnitary R 0 t (u.vector R) := by
  have he := (crossing h hl u).evolution t
  rw [continuation_lower, continuation_zero] at he
  exact he.symm

theorem word_reflection (u : WedgeWord n) :
    polar (wedgeSpace h hl) (u.vector R) = reflectionMap R (u.vector R) := by
  have he := (crossing h hl u).reflection
  rw [continuation_top, continuation_zero] at he
  exact he.symm

private theorem ordered_total (h : Pair E R) : Total
    (fun u : Σ n, WedgeWord n => u.2.vector R) := h.total_wedge_words

/-- Additive modular time is physical rapidity. -/
theorem wedge_boost (t : ℝ) :
    unitary (wedgeSpace h hl) t = boostUnitary R 0 t := by
  apply LinearIsometryEquiv.ext
  refine (ordered_total h).induction (P := fun v =>
    unitary (wedgeSpace h hl) t v = boostUnitary R 0 t v)
    (isClosed_eq (unitary _ _).continuous (boostUnitary _ _ _).continuous)
    (fun u => word_motion h hl u.2 t) (by rw [map_zero,map_zero]) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    rw [map_smul, map_smul, hx]

/-- The polar involution is the spacetime edge reflection. -/
theorem wedge_reflection :
    conjugation (wedgeSpace h hl) = reflectionMap R := by
  apply LinearIsometryEquiv.ext
  refine (ordered_total h).induction (P := fun v =>
    conjugation (wedgeSpace h hl) v = reflectionMap R v)
    (isClosed_eq (conjugation _).continuous (reflectionMap _).continuous)
    (fun u => word_reflection h hl u.2) (by rw [map_zero,map_zero]) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    rw [map_smulₛₗ, map_smulₛₗ, hx]

theorem wedge_mirror : mirror (right_standard h hl) = wedgeConjugation R := by
  unfold mirror modularConjugation wedgeConjugation
  congr 1
  exact wedge_reflection h hl

include h hl in
theorem wedge_duality : (right R).commutant = left R := by
  have hc := right_standard h hl
  have he : (mirror hc).image (right R) = (right R).commutant :=
    conjugation_image hc.1 hc.2
  rw [← he, wedge_mirror h hl, mirror_right]

include h hl in
theorem boost_eq (r : ℝ) :
    boostAt (GNS.vacuum R) (right R) r = boostUnitary R 0 (Real.log r) := by
  rw [boostAt_eq (right_standard h hl)]
  exact wedge_boost h hl _

include h hl in
theorem boost_image {r : ℝ} (hr : 0 < r) (O : Set Wedge.Point) :
    Wedge.conjugate (boostAt (GNS.vacuum R) (right R) r) (magnetic R O) =
      magnetic R (Wedge.boost r '' O) := by
  rw [boost_eq h hl, magnetic, Edge.localAlg_boost, Real.exp_log hr]
  rfl

theorem mirror_image (O : Set Wedge.Point) :
    (mirror (right_standard h hl)).image (magnetic R O) =
      magnetic R (Wedge.reflect ⁻¹' O) := by
  rw [wedge_mirror h hl]
  exact Edge.localAlg_mirror R O

end UniqueCFT.Modular.Bisognano
end
