module

public import UniqueCFT.Conformal.Modular.Table.Frame
public import UniqueCFT.Geometry.RayCut.Reserve
public import UniqueCFT.Entropy.Planar.Development
public import UniqueCFT.Entropy.Pulse.Reserve
public import UniqueCFT.Entropy.WordMotion
public import UniqueCFT.Geometry.Pulse.RailCover
import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Positivity

/-! Compact interior tests and common cyclic regions derived from the
physical net and the two quadratic bounds in the rest frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Geometry.RayCut Entropy.PulseWord.Algebra
open Entropy.Pulse (planeNet compactTests_develop)
open Entropy.Sweep (PlanarLocal)
open Geometry.Pulse (develop foot_mem otherFoot_mem mem_shadow plane)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {g f : Profile} {C R : ℝ}
    {X : VonNeumannAlgebra H} {A : Set Point}

/-- All the curved cuts used below are unitary images of one flat
cut. Only the latter needs a direct supply of interior tests. -/
structure Flat (S : System H) : Prop where
  cyclic : ∀ U, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) S.modular.vacuum
  reserve : Nonempty (Interior S.modular.vacuum (S.net.cut 0).commutant)

theorem opposite_flat : opposite 0 = develop {z : ℂ | z.im < 0} := by
  rw [opposite, neg_zero, show (0 : Profile) = const 0 from rfl, region_const]
  ext p
  change (0 < -p.1 ∧ 0 < -p.2.2) ↔ p ∈ develop _
  constructor
  · rintro ⟨hp,hq⟩ z hz
    change z.im < 0
    by_contra! he
    apply (mem_shadow.mp hz)
    apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
    change 0 < (p.1 - z.im) * (p.2.2 - z.im)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · intro hp
    exact ⟨neg_pos.mpr (hp (otherFoot_mem p)), neg_pos.mpr (hp (foot_mem p))⟩

theorem flat_of_plane [TopologicalSpace.SeparableSpace H] (D : CutData S)
    (hr : Realized S.modular (S.net.cut 0))
    (hv : ∀ U, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) S.modular.vacuum)
    (hp : PlanarLocal (planeNet S.net)) : Flat S := by
  have hc : Continuous (0 : Profile) := continuous_const
  have hg : Subquadratic 0 := Subquadratic.of_bounded (M := 0) (fun _ => by simp)
  have he : Cyclic (S.net.alg (opposite 0)).commutant S.modular.vacuum := by
    rw [← D.dual hc hg, VonNeumannAlgebra.commutant_commutant]
    exact hr.cyclic
  have ht := compactTests_develop hp (isOpen_lt Complex.continuous_im
    (continuous_const (y := (0 : ℝ))))
  rw [← opposite_flat] at ht
  refine ⟨hv, ?_⟩
  rw [D.dual hc hg]
  exact ⟨ht.some.toInterior D.locality hv (isOpen_opposite 0) he
    (fun _ hk _ => opposite_reserve hc hg hk)⟩

theorem opposite_interior (d : Flat S) (hc : Continuous g) (hg : Subquadratic g) :
    Nonempty (Interior S.modular.vacuum (S.net.cut g).commutant) := by
  let u := (S.flow (quad 1) 1)⁻¹ * S.flow (g+quad 1) 1
  have hu : u S.modular.vacuum = S.modular.vacuum := by
    have hq : Allowed (quad 1) := Allowed.parabolic one_pos 0 0
    simp only [u, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      (S.path (hg.lift hc one_pos)).fix, ← Flow.neg, (S.path hq).fix]
  rw [S.cut_unbounded hg hc one_pos, conjugate_commutant]
  have ht := d.reserve.some.conjugate u
  rw [hu] at ht
  exact ⟨ht⟩

theorem large_approximable (d : Flat S) (hf : S.Exact f) (hc : Continuous g)
    (hg : Subquadratic g) : Approximable (S.net.cut (f + g)).commutant := by
  rw [← (hf.path hg hc).move, conjugate_commutant]
  exact ⟨_, (opposite_interior d hc hg).some.matrix.conjugate _⟩

theorem common_interior (D : CutData S) (hc : Continuous g) (hg : Subquadratic g)
    (hb : ∀ y, -C * (1 + y ^ 2) ≤ g y) :
    S.net.alg (inside C) ≤ (S.net.cut g).commutant := by
  rw [D.dual hc hg]
  exact S.net.mono (inside_subset hb)

theorem common_exterior (hcent : central R ⊆ A) (hg : ∀ y, g y ≤ y ^ 2 / (2 * R))
    (hf : ∀ y, f y ≤ R / 8)
    (he : (join (S.net.cut g).commutant X).commutant = S.net.alg A) :
    S.net.alg (outside R) ≤ (join (S.net.cut (f + g)).commutant X).commutant := by
  rw [commutant_join, VonNeumannAlgebra.commutant_commutant, le_meet]
  refine ⟨S.net.mono (outside_subset hg hf), ?_⟩
  have hi : S.net.alg (outside R) ≤ S.net.alg A :=
    S.net.mono (Set.inter_subset_left.trans hcent)
  rw [← he] at hi
  exact hi.trans (anti (le_join_right _ _))

theorem physical_frame (d : Flat S)
    (hR : 0 < R) (hf : S.Exact f) (hf₀ : 0 ≤ f) (hf₁ : ∀ y, f y ≤ R / 8)
    (hc : Continuous g) (hg : Subquadratic g) (hb : ∀ y, g y ≤ y ^ 2 / (2 * R))
    (hx : Approximable X) (ha : Apart (S.net.cut (f + g)).commutant X)
    (hcent : central R ⊆ A)
    (he : (join (S.net.cut g).commutant X).commutant = S.net.alg A) :
    Nonempty (Frame S.modular.vacuum (S.net.cut g).commutant
      (S.net.cut (f + g)).commutant X) := by
  have hV := d.cyclic _ (outside_open R) (outside_nonempty hR)
  exact ⟨⟨anti (S.net.cut_anti (le_add_of_nonneg_left hf₀)), ha,
    (opposite_interior d hc hg).some, large_approximable d hf hc hg,
    hx, Entropy.PulseWord.Algebra.Cyclic.mono hV (common_exterior hcent hb hf₁ he)⟩⟩

end UniqueCFT.Modular.Table
end
