module

public import UniqueCFT.Geometry.Wedge.Transport

/-!
# From planar cut duality to commuting profile translations

The only use of modular reflection is on the base wedge and on the
individual half-sided paths. The proof needs exact duality for each of
the two nonnegative pieces of a signed perturbation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The action of modular conjugation on algebras. The geometric
reflection and time reversal of the individual paths are separate
from the limiting duality of a cut. -/
structure Reflection (S : System H) where
  mirror : VonNeumannAlgebra H → VonNeumannAlgebra H
  base : mirror (S.net.cut 0) = (S.net.cut 0).commutant
  geometric : ∀ U, IsOpen U → mirror (S.net.alg U) = S.net.alg (reflect ⁻¹' U)
  reverse : ∀ {f : Profile}, Allowed f → ∀ t,
    mirror (conjugate (S.flow f t) (S.net.cut 0)) =
      conjugate (S.flow f (-t)) (mirror (S.net.cut 0))

/-- Witnesses for the spacelike approximations. The error need not
have a rate relative to the opening angle. -/
structure Approximation (N : Net H) (f : Profile) where
  L : ℝ
  M : ℝ
  continuous : Continuous f
  slope : Slope f L
  height : ∀ x, f x ∈ Icc (0 : ℝ) M
  tilt : ℕ → ℝ
  err : ℕ → ℝ
  sample : ℕ → Profile
  tilt_zero : Tendsto tilt atTop (𝓝 0)
  err_zero : Tendsto err atTop (𝓝 0)
  plane : ∀ᶠ i in atTop, Approx f (sample i) M (tilt i) (err i) ∧
    Nonempty (PlaneCut N.alg (tilt i) (sample i))

namespace System

variable {S : System H} {f g : Profile}

/-- Exact transport of all cuts by the given profile. -/
structure Exact (S : System H) (f : Profile) : Prop where
  allowed : Allowed f
  move : ∀ g, conjugate (S.flow f 1) (S.net.cut g) = S.net.cut (f+g)

theorem inverse_of_dual (R : Reflection S) (hf : Allowed f) (hn : Allowed (-f))
    (hd : (S.net.cut f).commutant = S.net.alg (opposite f)) (t : ℝ) :
    S.flow (-f) t = (S.flow f t)⁻¹ := by
  have h := R.reverse hn 1
  rw [(S.path hn).move, R.base, ← conjugate_commutant] at h
  have hm : R.mirror (S.net.cut (-f)) = S.net.alg (opposite f) :=
    R.geometric _ (isOpen_region _)
  rw [hm, ← hd] at h
  have he := congrArg VonNeumannAlgebra.commutant h
  rw [VonNeumannAlgebra.commutant_commutant, VonNeumannAlgebra.commutant_commutant,
    Flow.neg] at he
  have hp : conjugate (S.flow (-f) 1) (S.net.cut f) = S.net.cut 0 := by
    rw [he, ← conjugate_mul, mul_inv_cancel, conjugate_one]
  have hv : 1 = S.flow (-f) t * S.flow f t :=
    (S.path hn).compose (S.path hf) (Path.trivial _ _) hp t
  apply mul_right_cancel (b := S.flow f t)
  rw [inv_mul_cancel, ← hv]

theorem exact_of_dual (R : Reflection S) (hf : Allowed f) (hn : Allowed (-f))
    (hd : (S.net.cut f).commutant = S.net.alg (opposite f)) : S.Exact f := by
  refine ⟨hf, fun g => le_antisymm (S.move_le hf _) ?_⟩
  have he := S.move_le hn (f+g)
  rw [inverse_of_dual R hf hn hd, neg_add_cancel_left] at he
  simpa only [← conjugate_mul, mul_inv_cancel, conjugate_one] using
    conjugate_mono (S.flow f 1) he

theorem exact_of_plane {T : Translation H} (R : Reflection S)
    (hc : T.Covariant S.net.alg) (hl : Local S.net.alg) (P : Approximation S.net f) :
    S.Exact f := by
  have hn : Allowed (-f) := Allowed.bounded (k := -P.M) (M := 0) fun x =>
    ⟨neg_le_neg (P.height x).2, neg_nonpos.mpr (P.height x).1⟩
  exact exact_of_dual R (Allowed.bounded P.height) hn
    (dual_of_plane hc hl P.continuous P.slope P.tilt_zero P.err_zero P.plane)

namespace Exact

theorem commute (h : S.Exact f) (hg : Allowed g) (s t : ℝ) :
    Commute (S.flow f s) (S.flow g t) :=
  (S.path h.allowed).commute (S.path hg) (S.path (h.allowed.add hg)) (h.move g) s t

theorem product (h : S.Exact f) (hg : Allowed g) (t : ℝ) :
    S.flow (f+g) t = S.flow f t * S.flow g t :=
  (S.path h.allowed).compose (S.path hg) (S.path (h.allowed.add hg)) (h.move g) t

theorem add (hf : S.Exact f) (hg : S.Exact g) : S.Exact (f+g) := by
  refine ⟨hf.allowed.add hg.allowed, fun u => ?_⟩
  rw [hf.product hg.allowed, conjugate_mul, hg.move, hf.move, add_assoc]

theorem neg (hf : S.Exact f) (hn : Allowed (-f)) : S.Exact (-f) := by
  have hp : conjugate (S.flow f 1) (S.net.cut (-f)) = S.net.cut 0 := by
    rw [hf.move, add_neg_cancel]
  have he : 1 = S.flow f 1 * S.flow (-f) 1 :=
    (S.path hf.allowed).compose (S.path hn) (Path.trivial _ _) hp 1
  have hi : S.flow (-f) 1 = (S.flow f 1)⁻¹ := by
    apply mul_left_cancel (a := S.flow f 1)
    rw [mul_inv_cancel, ← he]
  refine ⟨hn, fun u => ?_⟩
  rw [hi]
  simpa only [hf.move, add_neg_cancel_left] using
    conjugate_inv (S.flow f 1) (S.net.cut (-f+u))

end Exact

theorem exact_signed {T : Translation H} (R : Reflection S)
    (hc : T.Covariant S.net.alg) (hl : Local S.net.alg)
    (P : Approximation S.net f) (Q : Approximation S.net g) : S.Exact (f-g) := by
  have hn : Allowed (-g) := Allowed.bounded (k := -Q.M) (M := 0) fun x =>
    ⟨neg_le_neg (Q.height x).2, neg_nonpos.mpr (Q.height x).1⟩
  rw [sub_eq_add_neg]
  exact (exact_of_plane R hc hl P).add ((exact_of_plane R hc hl Q).neg hn)

end System
end UniqueCFT.Geometry.Wedge
end
