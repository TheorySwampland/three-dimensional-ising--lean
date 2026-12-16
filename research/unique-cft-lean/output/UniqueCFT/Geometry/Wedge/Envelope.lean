module

public import UniqueCFT.Geometry.Wedge.Strong
import Mathlib.Tactic.Linarith

/-!
# Passing exact duality through quadratic envelopes

Two translations by a small positive parabola absorb both signs of
the approximation error. No convergence of the profile generators,
spectral measures, or unbounded commutators enters the argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.System

open Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {f g r : Profile}

theorem reflected_motion (R : Reflection S) (hf : Allowed f) :
    S.net.alg (reflect ⁻¹' region f) =
      conjugate (S.flow f (-1)) (S.net.cut 0).commutant := by
  rw [← R.geometric _ (isOpen_region f), ← R.base, ← R.reverse hf, (S.path hf).move]
  rfl

theorem Exact.dual (h : S.Exact f) (R : Reflection S) (hn : Allowed (-f)) :
    (S.net.cut f).commutant = S.net.alg (opposite f) := by
  have hm : conjugate (S.flow f 1) (S.net.cut (-f)) = S.net.cut 0 := by
    rw [h.move, add_neg_cancel]
  have hi : 1 = S.flow f 1 * S.flow (-f) 1 :=
    (S.path h.allowed).compose (S.path hn) (Path.trivial _ _) hm 1
  have he : S.flow (-f) (-1) = S.flow f 1 := by
    rw [Flow.neg]
    apply mul_right_cancel (b := S.flow (-f) 1)
    rw [inv_mul_cancel, ← hi]
  rw [opposite, reflected_motion R hn, he, ← conjugate_commutant, (S.path h.allowed).move]

/-- The first comparison is on the right wedge, the second on its
geometrically reflected partner. Each costs one parabolic motion. -/
theorem squeeze_commutant (R : Reflection S) (hg : S.Exact g) (hn : Allowed (-g))
    (hr : IsParabola r) (he : ∀ y, |g y - f y| ≤ r y) :
    conjugate (S.flow r (-1) * S.flow r (-1)) (S.net.cut f).commutant ≤
      S.net.alg (opposite f) := by
  have hu : f ≤ g + r := by
    intro y
    rw [Pi.add_apply]
    linarith only [(abs_le.mp (he y)).1]
  have hl : -f ≤ -g + r := by
    intro y
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith only [(abs_le.mp (he y)).2]
  have ha : (S.net.cut f).commutant ≤
      conjugate (S.flow r 1) (S.net.alg (opposite g)) := by
    rw [← hg.dual R hn, ← conjugate_commutant, S.parabolic_move hr hg.allowed]
    intro A hA
    exact VonNeumannAlgebra.mem_commutant_iff.mpr
      (fun B hB => VonNeumannAlgebra.mem_commutant_iff.mp hA _ (S.net.cut_anti hu hB))
  have hb : conjugate (S.flow r (-1)) (S.net.cut f).commutant ≤ S.net.alg (opposite g) := by
    rw [Flow.neg, conjugate_le, inv_inv]
    exact ha
  have hc : S.net.alg (reflect ⁻¹' region (-g+r)) ≤ S.net.alg (opposite f) :=
    S.net.mono (preimage_mono (region_anti hl))
  have hd := (S.path hr.allowed).compose (S.path hn) (S.path (hn.add hr.allowed))
    (S.parabolic_move hr hn) (-1)
  rw [reflected_motion R (hn.add hr.allowed), hd, conjugate_mul,
    ← reflected_motion R hn] at hc
  rw [conjugate_mul]
  exact (conjugate_mono _ hb).trans hc

/-- The limiting profile need not be bounded. The approximants only
need exact transport and an admissible negative. -/
theorem dual_of_envelopes {ι : Type*} {l : Filter ι} [l.NeBot]
    (R : Reflection S) (hs : S.Strong) (hl : Local S.net.alg)
    {d : ι → ℝ} {u : ι → Profile} (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ i in l, 0 < d i ∧ S.Exact (u i) ∧ Allowed (-(u i)) ∧
      ∀ y, |u i y - f y| ≤ d i * (1+y^2)) :
    (S.net.cut f).commutant = S.net.alg (opposite f) := by
  have hp := hs.padding hd (h.mono fun _ hi => hi.1)
  apply le_antisymm _ (hl.opposite_le f)
  apply (hp.inv.mul hp.inv).closed
  filter_upwards [h] with i hi
  have he : ∀ y, |u i y - f y| ≤ parabola (d i) 0 (d i) y := by
    intro y
    simpa only [parabola, sub_zero, mul_add, mul_one] using hi.2.2.2 y
  have hw := squeeze_commutant R hi.2.1 hi.2.2.1 (show IsParabola (parabola (d i) 0 (d i))
    from ⟨_, _, _, hi.1, rfl⟩) he
  simpa only [Flow.neg, Net.cut] using hw

end UniqueCFT.Geometry.Wedge.System
end
